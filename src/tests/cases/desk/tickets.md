# 문의 처리

기획 수준: 확정(잠정 결정을 현업이 모두 확인함)

## 업무 흐름: 문의 상태

```mermaid
stateDiagram-v2
    state "접수" as Open
    state "해결" as Solved
    state "종료" as Closed
    [*] --> Open
    Open --> Solved: 해결 처리
    Solved --> Open: 다시 열기
    Solved --> Closed: 종료 처리
    Closed --> [*]
```

- 처음: 접수
- 끝: 종료

- '접수' 상태에서 '해결 처리'가 일어나면 '해결' 상태가 된다. (주체: 문의 처리 권한을 가진 계정)
- '해결' 상태에서 '다시 열기'가 일어나면 '접수' 상태가 된다. (주체: 문의 처리 권한을 가진 계정)
- '해결' 상태에서 '종료 처리'가 일어나면 '종료' 상태가 된다. (주체: 문의 처리 권한을 가진 계정)
- 위에 적은 경우가 아니면 다음 사건은 받아들이지 않는다: '해결 처리', '다시 열기', '종료 처리'

## 권한

- 문의 조회 (ViewTicket)
  - 부여하는 주체: 상담원
- 문의 처리 (HandleTicket)
  - 필요한 곳: 문의 상태의 '해결 처리', 문의 상태의 '다시 열기', 문의 상태의 '종료 처리'
  - 부여하는 주체: 상담원

## 부록

아래는 개발자를 위한 정리이다.
기본 자료형은 Text(글자), Int(정수), Decimal(소수), Money(금액), Bool(참 또는 거짓), Timestamp(시각), Duration(기간), Day(일), Week(주), Month(월)이다. 시간 값은 next(다음), before(이전), month_of(일이 속한 월)로 계산하고, 자료형 뒤의 물음표는 비어 있을 수 있음을, list는 여러 개를 뜻한다.

### 엔티티

| 이름 | 유일성 키 | 필드 | 근거 |
|---|---|---|---|
| 고객 (Customer) | id | id (식별자): Text<br>contact (연락처): Text | - |
| 문의 (Ticket) | id | id (식별자): Text<br>title (제목): Text<br>customer (고객): Customer | - |
