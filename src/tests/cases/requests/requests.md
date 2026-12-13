# 자세 라벨 작업

기획 수준: 확정(잠정 결정을 현업이 모두 확인함)

## 업무 흐름: 작업 흐름

```mermaid
stateDiagram-v2
    state "대기" as Waiting
    state "진행 중" as Running
    state "완료" as Done
    [*] --> Waiting
    Waiting --> Running: 시작 (Labeler)
    Running --> Done: 완료 처리 (Labeler)
```

- 처음: 대기
- 끝나지 않고 처음 상태로 돌아가며 반복되는 흐름
- 건마다 따로 진행되는 대상: 작업
- 다른 사건이 변경: '선택 작업 재개' -> 대기

- '대기' 상태에서 '시작'이 일어나면 '진행 중' 상태가 된다. (주체: Labeler) (함께 변경: 작업 잠금 = Held)
- '진행 중' 상태에서 '완료 처리'가 일어나면 '완료' 상태가 된다. (주체: Labeler) (함께 변경: 작업 잠금 = Free)
- 위에 적은 경우가 아니면 다음 사건은 받아들이지 않는다: '시작', '완료 처리'

## 업무 흐름: 작업 잠금

진행 중인 작업을 다른 사람이 건드리지 못하게 막는다.

```mermaid
stateDiagram-v2
    [*] --> Free
```

- 처음: Free
- 끝나지 않고 처음 상태로 돌아가며 반복되는 흐름
- 건마다 따로 진행되는 대상: 작업
- 다른 사건이 변경: 작업 흐름의 '시작' -> Held
- 다른 사건이 변경: 작업 흐름의 '완료 처리' -> Free


## 요청

### 경계 맞춤

경계선을 가장 가까운 꼭짓점에 붙인다.

- 꼭짓점이 '유효하지 않음'일 때 받아들이지 않는다.
  - 근거: 꼭짓점이 잘못되면 경계를 붙이지 않는다.
- 그 밖에는 받아들인다. (주체: 자세 편집 권한을 가진 계정, 자세 검수 권한을 가진 계정)

### 선택 작업 재개

고른 작업을 한꺼번에 대기로 되돌린다.

- `∀ t ∈ Task : t.picked = Yes ⇒ t.Flow ∈ {Waiting, Done}` 조건이 성립할 때 다음을 변경한다: 작업 t마다 t.picked가 'Yes'일 때 작업 흐름 = 대기. (주체: 작업 재개 권한을 가진 계정)
- 그 밖에는 받아들이지 않는다.
  - 근거: 진행 중인 작업이 하나라도 섞이면 아무것도 바꾸지 않는다.

### 사유 기록

검수자가 고른 사유를 선택한 작업마다 남기고, 사유 없음을 고르면 남긴 사유를 지운다.

- 사건 '사유 기록'의 입력: 보류 사유(없음 포함)
- 다음을 변경한다: 작업 t마다 t.picked가 'Yes'일 때 보류 사유 = 고른 보류 사유. (주체: 자세 검수 권한을 가진 계정)

## 권한

- 자세 편집 (EditPose)
  - 필요한 곳: '경계 맞춤'
  - 부여하는 주체: Labeler
- 자세 검수 (ReviewPose)
  - 필요한 곳: '경계 맞춤', '사유 기록'
  - 부여하는 주체: Reviewer
- 작업 재개 (ReopenTask)
  - 필요한 곳: '선택 작업 재개'
  - 부여하는 주체: Reviewer

## 항상 성립하는 조건

- 잠긴 작업은 항상 진행 중이다.

## 동시 요청

- 시작 상태에서 작업 재개의 '선택 작업 재개' (Task1 picked 'Yes', Task2 picked 'Yes')와 Labeler의 'Task1 작업 흐름 시작'을 함께 요청하면 처리 순서에 따라 결과가 상이하다. 작업 재개의 '선택 작업 재개' (Task1 picked 'Yes', Task2 picked 'Yes') 다음 Labeler의 'Task1 작업 흐름 시작' 순서이면 Task1 작업 흐름이 '진행 중', Task1 작업 잠금이 'Held'인 상태가 된다. Labeler의 'Task1 작업 흐름 시작' 다음 작업 재개의 '선택 작업 재개' (Task1 picked 'Yes', Task2 picked 'Yes') 순서이면 작업 재개의 '선택 작업 재개' (Task1 picked 'Yes', Task2 picked 'Yes')는 처리되지 않는다.

## 부록

아래는 개발자를 위한 정리이다.
기본 자료형은 Text(글자), Int(정수), Decimal(소수), Money(금액), Bool(참 또는 거짓), Timestamp(시각), Duration(기간), Day(일), Week(주), Month(월)이다. 시간 값은 next(다음), before(이전), month_of(일이 속한 월)로 계산하고, 자료형 뒤의 물음표는 비어 있을 수 있음을, list는 여러 개를 뜻한다.

### 식

- held_while_running: `∀ t ∈ Task : t.Lock = Held ⇒ t.Flow = Running`

### 열거형

| 이름 | 값 | 근거 |
|---|---|---|
| 꼭짓점 (Vertex) | Valid, Invalid (유효하지 않음) | - |
| Flag | No, Yes | - |
| 보류 사유 (Reason) | Blurry (흐림), Occluded (가림) | - |

### 엔티티

| 이름 | 유일성 키 | 필드 | 근거 |
|---|---|---|---|
| 작업 (Task) | id | id: Text<br>picked: Flag<br>reason (보류 사유): Reason? [처음 값: none] | 작업자가 맡는 라벨 작업 한 건이다. |
