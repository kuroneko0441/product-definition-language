"""Partitions of the nodes of a graph whose nodes cannot be told apart by their labels and the steps they take."""

from collections.abc import Callable, Hashable, Iterable, Iterator


def refined(nodes: list[tuple], edges: dict[tuple, list[tuple]], labels: dict[tuple, tuple]) -> dict[tuple, int]:
    """Splits the nodes until two nodes of one class have the same label and steps into the same classes."""
    classes: dict[tuple, int] = {}
    numbers: dict[tuple, int] = {}
    for node in nodes:
        classes[node] = numbers.setdefault(labels[node], len(numbers))
    count = len(numbers)
    while True:
        numbers = {}
        following = {}
        for node in nodes:
            signature = (classes[node], frozenset(classes[target] for target in edges[node]))
            following[node] = numbers.setdefault(signature, len(numbers))
        if len(numbers) == count:
            return following
        classes, count = following, len(numbers)


def labeled_classes(nodes: list[Hashable], edges: dict, labels: dict) -> dict:
    """Splits the nodes until two nodes of one class have the same label and take steps with the same labels into the same classes."""
    numbers: dict[Hashable, int] = {}
    classes = {node: numbers.setdefault(labels[node], len(numbers)) for node in nodes}
    count = len(numbers)
    while True:
        numbers = {}
        following = {
            node: numbers.setdefault((classes[node], frozenset((label, classes[target]) for label, target in edges[node])), len(numbers))
            for node in nodes
        }
        if len(numbers) == count:
            return following
        classes, count = following, len(numbers)


def components(nodes: Iterable[tuple], following: Callable[[tuple], Iterable[tuple]]) -> list[list[tuple]]:
    """Returns the strongly connected components of a graph, each after the components that it reaches."""
    order: dict[tuple, int] = {}
    low: dict[tuple, int] = {}
    stack: list[tuple] = []
    waiting: set[tuple] = set()
    result: list[list[tuple]] = []

    def enter(node: tuple) -> tuple[tuple, Iterator[tuple]]:
        order[node] = low[node] = len(order)
        stack.append(node)
        waiting.add(node)
        return node, iter(following(node))

    # Tarjan's algorithm with its own stack, because a path of configurations can be longer than the recursion limit.
    for root in nodes:
        if root in order:
            continue
        work = [enter(root)]
        while work:
            node, targets = work[-1]
            unvisited = None
            for target in targets:
                if target not in order:
                    unvisited = target
                    break
                if target in waiting:
                    low[node] = min(low[node], order[target])
            if unvisited is not None:
                work.append(enter(unvisited))
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == order[node]:
                component = [stack.pop()]
                while component[-1] != node:
                    component.append(stack.pop())
                waiting.difference_update(component)
                result.append(component)
    return result


def stuttered(nodes: list[tuple], edges: dict[tuple, list[tuple]], labels: dict[tuple, tuple]) -> tuple[dict[tuple, int], set[tuple]]:
    """Splits the nodes into the classes of divergence-preserving branching bisimulation, and returns the nodes that can stay in their class forever.

    Two nodes of one class have the same label, reach the same other classes through steps that stay in their class, and can both stay in it forever or neither can.
    """
    numbers: dict[tuple, int] = {}
    classes = {node: numbers.setdefault(labels[node], len(numbers)) for node in nodes}
    count = len(numbers)
    while True:
        leaving: dict[tuple, frozenset[int]] = {}
        diverging: set[tuple] = set()
        inert = {node: [target for target in edges[node] if classes[target] == classes[node]] for node in nodes}
        for component in components(nodes, inert.__getitem__):
            members = set(component)
            exits: set[int] = set()
            endless = len(component) > 1
            for node in component:
                for target in edges[node]:
                    if classes[target] != classes[node]:
                        exits.add(classes[target])
                    elif target not in members:
                        exits |= leaving[target]
                        endless = endless or target in diverging
                    elif target == node:
                        endless = True
            for node in component:
                leaving[node] = frozenset(exits)
            if endless:
                diverging |= members
        numbers = {}
        following = {node: numbers.setdefault((classes[node], node in diverging, leaving[node]), len(numbers)) for node in nodes}
        if len(numbers) == count:
            return following, diverging
        classes, count = following, len(numbers)
