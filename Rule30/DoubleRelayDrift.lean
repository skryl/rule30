import Rule30.DoubleRelaySplitInput

/-!
After the Y-zero branch the same controller keeps moving east.
The residual X gap loses one 512-cell unit every 256 ticks. The
previously negative bank now stores a growing positive count.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
open Ruler

def span (q : Nat) : Nat := 256*q
def turn (q : Nat) := decide (q%2=0)
def charge (q : Nat) := (q+1)/2
def base (q : Nat) := frame Balance.basis (span q)
def site (r q : Nat) : Int := Split.line r+span q
def center (x : Row) (q : Nat) : Row := fun j => x (j+span q)

structure Flow (x : Row) (r q : Nat) : Prop where
  west : Contact.Before x (run Balance.basis (span q)) (site r q)
  mark : x (site r q)=true

variable {x : Row} {r q : Nat}

theorem baseNext (q : Nat) : base (q+1)=next (base q) := by
  rw [base,span,Nat.mul_succ,Ruler.add]
  rfl

theorem flip (q : Nat) : turn (q+1)=(!turn q) := by
  simp only [turn]
  by_cases p : q%2=0
  · rw [decide_eq_true p,decide_eq_false (by omega)];rfl
  rw [decide_eq_false p,decide_eq_true (by omega)];rfl

theorem clock (q : Nat) :
    Code (base q) (turn q) (low (base q)) (high (base q)) ∧ raw (base q)=charge q%4 := by
  induction q with
  | zero =>
    rw [base,show span 0=0 by rfl,Ruler.origin]
    exact ⟨Balance.upper.code,rfl⟩
  | succ q ih =>
    rw [baseNext,flip]
    constructor
    · rw [ih.1.step.bits.2.1,ih.1.step.bits.2.2]
      exact ih.1.step
    rw [ih.1.cycle.2.1,ih.1.bits.1,ih.2,charge,charge,turn]
    by_cases p : q%2=0
    · rw [decide_eq_true p,Bool.toNat_true];omega
    rw [decide_eq_false p,Bool.toNat_false];omega

theorem fromZero (h : Split.Ready x r 0) : Flow x r 0 := by
  refine ⟨?_,h.mark⟩
  intro j hj
  rw [h.west _ (by exact hj),Split.bank,Contact.place,show j+512*↑(0:Nat)=j by omega]
  rfl

theorem Flow.toZero (h : Flow x r 0) : Split.Ready x r 0 := by
  refine ⟨?_,h.mark⟩
  intro j hj
  rw [h.west _ (by exact hj),Split.bank,Contact.place,show j+512*↑(0:Nat)=j by omega]
  rfl

theorem Flow.prefix (h : Flow x r q) (j : Int) (hi : j<Split.line r) :
    center x q j=base q j := h.west _ (by unfold site;omega)

theorem Flow.blank (h : Flow x r q) (j : Int) (a : 20≤j) (b : j<Split.line r) :
    center x q j=false := by
  rw [h.prefix _ b,(clock q).1.blank _ a]

theorem Flow.front (h : Flow x r q) : Contact.Gap (center x q) (Split.line r) :=
  ⟨h.mark,h.blank⟩

theorem along (x : Row) (t q : Nat) (j : Int) :
    frame (center x q) t j=run x t (j+t+span q) := by
  have v := Recurrent.translate x t (-(span q:Int)) (j+t)
  simp only [Int.sub_neg] at v
  exact v

theorem Flow.next (h : Flow x (r+1) q) : Flow (run x 256) r (q+1) := by
  constructor
  · intro j hj
    rw [show span (q+1)=span q+256 by unfold span;omega,run_add Balance.basis]
    apply light_cone
    intro k _ hi
    exact h.west _ (by unfold site span Split.line at *;omega)
  have m := (h.front.many 256 (by unfold Split.line;omega)).one
  rw [along,show Split.line (r+1)-2*↑(256:Nat)+↑(256:Nat)+↑(span q)=site r (q+1)
      by unfold site span Split.line;omega] at m
  exact m

theorem Flow.after (h : Flow x r q) (n : Nat) (ok : n≤r) :
    Flow (run x (span n)) (r-n) (q+n) := by
  induction n with
  | zero => simpa [span,run] using h
  | succ n ih =>
    have a := ih (by omega)
    rw [show r-n=r-(n+1)+1 by omega] at a
    rw [show span (n+1)=span n+256 by unfold span;omega,run_add]
    exact a.next

theorem Flow.lock (h : Flow x r (q+1)) : Split.Locked x := by
  have a := Split.setup (q+1) 0
  have g := a.lock.many (span (q+1)-13)
  rw [←run_add,Nat.add_sub_of_le (by unfold span;omega)] at g
  intro j hj
  rw [h.west _ (by unfold site Split.line;omega)]
  have v := g j hj
  rw [a.lower _ _ (by unfold Split.line span;omega),Split.bank] at v
  have e : Contact.place (Balance.load 0) 0=Balance.basis := by
    funext k
    rw [Contact.place,show k+512*↑(0:Nat)=k by omega]
    rfl
  rw [e] at v
  exact v

theorem Flow.safe (h : Flow x r q) : ¬Split.alarm.eventually x := by
  cases q
  · exact h.toZero.never
  rintro ⟨t,f⟩
  exact (h.lock.many _).quiet f

theorem live (r y n : Nat) (ok : y+n≤r) :
    Flow (run (Split.seed r y) (512*y+span n)) (r-y-n) n := by
  have v := Split.live r y y (by omega) (by omega)
  rw [Nat.sub_self] at v
  rw [run_add]
  simpa using (fromZero v).after n (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
