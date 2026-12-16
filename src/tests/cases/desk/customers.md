# 고객 관리

기획 수준: 확정(잠정 결정을 현업이 모두 확인함)

## 업무 흐름: 계정 상태

```mermaid
stateDiagram-v2
    state "이용 중" as Active
    state "정지" as Suspended
    [*] --> Active
    Active --> Suspended: 정지
    Suspended --> Active: 정지 해제
```

- 처음: 이용 중
- 끝나지 않고 처음 상태로 돌아가며 반복되는 흐름

- '이용 중' 상태에서 '정지'가 일어나면 '정지' 상태가 된다. (주체: 고객 수정 권한을 가진 계정)
- '정지' 상태에서 '정지 해제'가 일어나면 '이용 중' 상태가 된다. (주체: 고객 수정 권한을 가진 계정)
- 위에 적은 경우가 아니면 다음 사건은 받아들이지 않는다: '정지', '정지 해제'

## 권한

- 고객 조회 (ViewCustomer)
  - 부여하는 주체: 관리자
- 고객 수정 (EditCustomer)
  - 필요한 곳: 계정 상태의 '정지', 계정 상태의 '정지 해제'
  - 부여하는 주체: 관리자

## 부록

아래는 개발자를 위한 정리이다.
기본 자료형은 Text(글자), Int(정수), Decimal(소수), Money(금액), Bool(참 또는 거짓), Timestamp(시각), Duration(기간), Day(일), Week(주), Month(월)이다. 시간 값은 next(다음), before(이전), month_of(일이 속한 월)로 계산하고, 자료형 뒤의 물음표는 비어 있을 수 있음을, list는 여러 개를 뜻한다.

### 열거형

| 이름 | 값 | 근거 |
|---|---|---|
| 고객 등급 (Grade) | Regular (일반), Gold (우수) | - |

### 엔티티

| 이름 | 유일성 키 | 필드 | 근거 |
|---|---|---|---|
| 고객 (Customer) | id | id (식별자): Text<br>name (이름): Text<br>grade (등급): Grade | - |
