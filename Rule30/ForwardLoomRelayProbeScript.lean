import Rule30.ForwardLoomRelayProbePass

/-! The first emitted token is absent from the literal tests.
Its leading bit arrives from the queue after the first pass. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Switch (Command State applyTo)

def measure (p : Phase) : Word → List Command
  | [] => [fun _ => .third]
  | false::w => id :: measure (p+1) w
  | true::w => (if p=1 then fun _ => .first else id) :: (control (p+1) w ++ [rebase])

def close : Word → List Command
  | [] => [id]
  | false::w => id :: close w
  | true::w => id :: (second w ++ [check true])

def commands (p : Phase) (w : Word) := measure p w ++ close w

def start (q : Phase) (head : Bool) : State :=
  if q=2 then tag (!head) else if head=decide (q=0) then tag head else .first

def forecast (s : State) : Word → Prop
  | [] => False
  | _::v => hazard s v

theorem length (p : Phase) (w : Word) : (commands p w).length=2*w.length+2 := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have a := ih (p+1)
      simp [commands,measure,close] at a ⊢
      omega
    have h := amount (p+1) w true
    simp [test] at h
    simp [commands,measure,close,second,h]
    omega

theorem script (p : Phase) (w : Word) (s : State) :
    runTest (commands p w) s ↔ direct p w=true ∨ forecast s (writes p w) := by
  induction w generalizing p with
  | nil => simp [runTest,commands,measure,close,direct,writes,forecast,applyTo]
  | cons b w ih =>
    cases b
    · simpa [commands,measure,close,direct,writes,runTest,applyTo] using ih (p+1)
    rw [direct,writes,if_pos rfl,forecast]
    have a : runTest (commands p (true::w)) s ↔
        runTest (both (p+1) w) (if p=1 then .first else s) := by
      by_cases h : p=1 <;> simp [commands,measure,close,both,runTest,applyTo,h]
    rw [a,replay]
    by_cases h : p=1
    · simp [h,hazard]
    simp [h]

theorem common (w : Word) :
    commands 0 (true::false::false::w)=commands 0 (false::false::true::w) := by
  simp [commands,measure,close,control,second,show inspect 1 false=id from rfl,
    show inspect 2 false=id from rfl,show tick false=id by funext s;cases s <;> rfl]

theorem unroll (q : Phase) (b : Bool) (v : Word) :
    hazard (start q (!b)) v ↔ Reach q (unpack (b::v)) := by
  rcases phases q with rfl|rfl|rfl
  · rw [show (0:Phase)=slot false from rfl,criterion]
    cases b
    · rw [paired];rfl
    rw [show value false (true::v)=.first from wrong false v]
    exact iff_of_true trivial (by decide)
  · rw [show (1:Phase)=slot true from rfl,criterion]
    cases b
    · rw [show value true (false::v)=.first from wrong true v]
      exact iff_of_true trivial (by decide)
    rw [paired];rfl
  rw [startTwo]
  cases b <;> rfl

theorem head (q : Phase) (w : Word) :
    forecast (start q (decide ((unpack w).head?=some true))) w ↔ Reach q (unpack w) := by
  cases w with
  | nil => exact iff_of_false id (empty q)
  | cons b v =>
    have h : decide ((unpack (b::v)).head?=some true)=(!b) := by cases b <;> rfl
    rw [h,forecast,unroll]

theorem classify (w : Word) :
    runTest (commands 0 w)
      (start (phase 0 w) (decide ((unpack (writes 0 w)).head?=some true))) ↔ marked w := by
  rw [script,head]
  exact (RelayAll.first w).symm

end Rule30.ForwardLoom.RelayAll.Probe
