"""Checks on the compiler source that the Python versions in use do not catch on their own."""

import ast
import unittest
from pathlib import Path

SOURCE = Path(__file__).parent.parent / "pdl"
FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)
# Python 3.12 inlines these comprehensions into the enclosing function, unlike generator expressions.
INLINED = (ast.ListComp, ast.SetComp, ast.DictComp)


def direct_nodes(scope: ast.AST):
    """Yields the nodes of a function body without entering nested functions or classes."""
    pending = list(ast.iter_child_nodes(scope))
    while pending:
        node = pending.pop()
        yield node
        if not isinstance(node, (*FUNCTIONS, ast.ClassDef)):
            pending.extend(ast.iter_child_nodes(node))


def nested_functions(scope: ast.AST) -> list[ast.AST]:
    return [node for node in direct_nodes(scope) if isinstance(node, FUNCTIONS)]


def comprehension_targets(node: ast.AST) -> set[str]:
    return {name.id for generator in node.generators for name in ast.walk(generator.target) if isinstance(name, ast.Name)}


def free_names(function: ast.AST) -> set[str]:
    """Returns the names that a function and the functions inside it read or write from enclosing scopes."""
    arguments = function.args
    bound = {argument.arg for argument in [*arguments.posonlyargs, *arguments.args, *arguments.kwonlyargs]}
    bound |= {argument.arg for argument in (arguments.vararg, arguments.kwarg) if argument is not None}
    used: set[str] = set()
    declared: set[str] = set()
    for node in direct_nodes(function):
        if isinstance(node, (ast.Nonlocal, ast.Global)):
            declared |= set(node.names)
        elif isinstance(node, ast.Name):
            (bound if isinstance(node.ctx, ast.Store) else used).add(node.id)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            bound.add(node.name)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            bound |= {(alias.asname or alias.name).split(".")[0] for alias in node.names}
        elif isinstance(node, (*INLINED, ast.GeneratorExp)):
            bound -= comprehension_targets(node)
    for nested in nested_functions(function):
        used |= free_names(nested)
    return (used - bound) | declared


class SourceTest(unittest.TestCase):
    def test_no_inlined_comprehension_rebinds_a_name_that_a_nested_function_closes_over(self):
        # On Python 3.12 and later such a comprehension leaves the cell of the name unbound, and the nested function raises NameError.
        clashes = []
        for path in sorted(SOURCE.glob("*.py")):
            for function in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
                if not isinstance(function, FUNCTIONS):
                    continue
                closed = set().union(*(free_names(nested) for nested in nested_functions(function)))
                for node in direct_nodes(function):
                    if isinstance(node, INLINED):
                        clashes += [f"{path.name}:{node.lineno}: {name}" for name in sorted(comprehension_targets(node) & closed)]
        self.assertEqual(clashes, [])


if __name__ == "__main__":
    unittest.main()
