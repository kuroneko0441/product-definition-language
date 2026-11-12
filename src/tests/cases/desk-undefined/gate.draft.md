# 출입구

## 초안

이 문서는 구멍이 남은 상태의 초안이며, 아래 구멍이 모두 해소되어야 확정된 기획서가 된다.

- DUPLICATE: screen GatePanel lists Visitor.name twice
- DUPLICATE: screen GatePanel is already defined on line 3
- UNDEFINED: Janitor that opens screen GatePanel is neither an actor nor a permission
- UNDEFINED: Visitor.badge shown by screen GatePanel is not a field
- UNDEFINED: Alarm shown by screen GatePanel is not defined
- UNDEFINED: Door.Slam triggered by screen GatePanel is not an event of a machine
- UNDEFINED: Bell.Ring triggered by screen GatePanel is not an event of a machine
- UNDEFINED: assumption night_shift of screen GatePanel is not declared as unknown

## 출입구 패널 (GatePanel)

### 여는 주체

| 항목 | 정의한 모듈 | 설명 |
|---|---|---|
| 경비원 | 문 | - |
| Janitor | - | - |

### 표시 항목

| 항목 | 정의한 모듈 | 설명 |
|---|---|---|
| 방문자의 이름 | 문 | - |
| 방문자의 badge | - | - |
| 문 | 문 | - |
| Alarm | - | - |
| 방문자의 이름 | 문 | - |

### 실행 이벤트

| 항목 | 정의한 모듈 | 설명 |
|---|---|---|
| 문의 '열기' | 문 | - |
| 문의 'Slam' | 문 | - |
| Bell의 'Ring' | - | - |

## GatePanel

### 실행 이벤트

| 항목 | 정의한 모듈 | 설명 |
|---|---|---|
| 문의 '잠그기' | 문 | - |
