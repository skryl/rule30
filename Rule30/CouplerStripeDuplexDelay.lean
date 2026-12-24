import Rule30.CouplerStripeDuplexContact

/-! After contact the two fixed cells at the head first return to
01 in four, six or eight ticks. The same measured bits that select
the return also select an update of the physical span. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def settled (x : Row) (i : Nat) :=
  x (2*↑i+1)=false ∧ x (2*↑i+2)=true
def Wait (x : Row) (i t : Nat) :=
  (∀j<t,¬settled (run x j) i) ∧ settled (run x t) i
def delay (s : Bits) := if s.1 then if s.2 then 8 else 4 else 6
def tail (x : Row) (i : Nat) := x (2*↑i+5) || x (2*↑i+6)

variable {x : Row} {i t : Nat} {c d : Bool}

theorem pulse (h : Mark x i c d) :
    ¬settled x i ∧ ¬settled (step x) i ∧ step x (2*↑i+3)=(c || d) ∧
    (settled (run x 2) i ↔ (c || d)=false) ∧
    ((c || d)=true → Mark (run x 2) i (!c) (c && d && tail x i)) := by
  let z : Int := 2*↑i
  have a : step x (z+1)=true := by
    rw [step,Int.add_sub_cancel,h.1 _ (by omega),high,
      show z+1+1=z+2 by omega,h.2.1,h.2.2.1]
    rfl
  have b : step x (z+2)=c := by
    rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,h.2.1,h.2.2.1,h.2.2.2.1]
    cases c <;> rfl
  have e : step x (z+3)=(c || d) := by
    rw [step,show z+3-1=z+2 by omega,show z+3+1=z+4 by omega,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
    cases c <;> cases d <;> rfl
  have f : step x (z+4)=localRule c d (x (z+5)) := by
    rw [step,show z+4-1=z+3 by omega,show z+4+1=z+5 by omega,h.2.2.2.1,h.2.2.2.2]
  have g : step x (z+5)=localRule d (x (z+5)) (x (z+6)) := by
    rw [step,show z+5-1=z+4 by omega,show z+5+1=z+6 by omega,h.2.2.2.2]
  have u : step (step x) (z+1)=false := by
    rw [step,Int.add_sub_cancel,advance h.1 _ (by omega),high,a]
    rfl
  have v : step (step x) (z+2)=(!(c || d)) := by
    rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,a,b,e]
    cases c <;> cases d <;> rfl
  refine ⟨fun p => Bool.false_ne_true (h.2.2.1.symm.trans p.2),
    fun p => Bool.false_ne_true (p.1.symm.trans a),e,?_,?_⟩
  · change (step (step x) (z+1)=false ∧ step (step x) (z+2)=true) ↔ _
    rw [u,v]
    simp
  intro p
  rw [p] at v
  refine ⟨advance (advance h.1),u,v,?_,?_⟩
  · change step (step x) (z+3)=_
    rw [step,show z+3-1=z+2 by omega,b,e,p]
    cases c <;> rfl
  change step (step x) (z+4)=((c && d) && (x (z+5) || x (z+6)))
  rw [step,show z+4-1=z+3 by omega,show z+4+1=z+5 by omega,e,f,g]
  cases c <;> cases d <;> cases x (z+5) <;> cases x (z+6) <;> first | rfl | contradiction

theorem long (h : Mark x i c d)
    (g : Wait (run x 2) i t) : Wait x i (t+2) := by
  have q := pulse h
  constructor
  · intro j l
    rcases show j=0 ∨ j=1 ∨ 2≤j by omega with a|a|a
    · subst j
      exact q.1
    · subst j
      exact q.2.1
    rw [show j=2+(j-2) by omega,run_add]
    exact g.1 _ (by omega)
  rw [Nat.add_comm,run_add]
  exact g.2

theorem baseWait (h : Mark x i false false) : Wait x i 2 := by
  have q := pulse h
  refine ⟨fun j l => ?_,q.2.2.2.1.mpr rfl⟩
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · exact q.1
  exact q.2.1

theorem four (h : Mark x i true false) : Wait x i 4 :=
  long h (baseWait (h.relay.2.2.2.2 rfl))

theorem six (h : Mark x i false true) : Wait x i 6 :=
  long h (four ((pulse h).2.2.2.2 rfl))

theorem Ready.release {s : Bits} (h : Ready x i s) : Wait x i (delay s) := by
  rcases s with ⟨a,b⟩
  cases a with
  | false => exact six h.1
  | true =>
    have p := (pulse h.1).2.2.2.2 rfl
    rw [tail,h.2.1,h.2.2] at p
    cases b with
    | false => exact long h.1 (baseWait p)
    | true => exact long h.1 (six p)

end Rule30.WriteChain.Duplex
