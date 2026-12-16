import Rule30.CouplerClock
import Rule30.QueueVetoAlarm

/-! Read ten specific bits at a single fixed site. The first high
excludes the blank approach. Seven samples reject every shifted
nonstation column. The final pair records a missing heartbeat. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)

def indices : List Nat := [0,1,3,6,7,8,11]

def report (x : Row) (t : Nat) :=
  637≤t ∧ run x (t-637) (-287)=true ∧
  (∀ i∈indices, run x (t-350+i) (-287)=clock i) ∧
  run x (t-13) (-287)=true ∧ run x t (-287)=false

def word (x : Row) (t : Nat) :=
  637≤t ∧ (∀ i<637, run x (t-637+i) (-287)=clock (12+i)) ∧ run x t (-287)=false

def Prepared (x : Row) (T : Nat) := ∀t, report x t → T+13≤t

private theorem small (i : Nat) (l : i∈indices) : i≤11 := by
  simp [indices] at l
  omega

set_option maxRecDepth 5000 in
theorem contains {x : Row} {t : Nat} (h : word x t) : report x t := by
  obtain ⟨e,l,b⟩ := h
  refine ⟨e,(l 0 (by decide)).trans (by decide),?_,?_,b⟩
  · intro i r
    have := small i r
    rw [show t-350+i=t-637+(287+i) by omega,l _ (by omega),
      clock,clock,show (12+(287+i))%13=i%13 by omega]
  rw [show t-13=t-637+624 by omega,l _ (by decide)];decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem distinct : ∀ d : Fin 41, 0<d.val → ∀ p : Fin 13,
    ¬∀ i∈indices, ground (p.val+i) d.val=clock i := by decide +kernel

private theorem apart (k s d : Nat) (l : 0<d) (r : d<41) :
    ¬∀ i∈indices, ground (s+i) (d+41*k)=clock i := by
  induction k generalizing s with
  | zero =>
    intro h
    apply distinct ⟨d,r⟩ l ⟨s%13,by omega⟩
    intro i u
    simpa only [ground,field,show (s%13+i)%13=(s+i)%13 by omega,Nat.mul_zero,Nat.add_zero]
      using h i u
  | succ k ih =>
    intro h
    apply ih (s+1)
    intro i u
    have e := h i u
    rw [show d+41*(k+1)=d+41*k+41 by omega,ground,skew,show s+i+1=s+1+i by omega] at e
    exact e

variable {x : Row} {T t a d : Nat}

theorem prepare (h : d%41≠0)
    (z : ∀u, u+286<a → run x u (-287)=false)
    (g : ∀u, a≤u → u+318<T → run x u (-287)=ground (u-a) d) : Prepared x T := by
  intro t w
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨l,j,b,_⟩ := w
  have k : a≤t-637+286 :=
    Nat.le_of_not_gt (fun y => Bool.false_ne_true ((z _ y).symm.trans j))
  apply apart (d/41) (t-350-a) (d%41) (by omega) (by omega)
  intro i v
  have := small i v
  have m := b i v
  rw [g _ (by omega) (by omega),show t-350+i-a=t-350-a+i by omega] at m
  rw [show d%41+41*(d/41)=d by omega]
  exact m

end Rule30.Coupler.Reed
