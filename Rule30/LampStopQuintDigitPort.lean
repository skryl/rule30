import Rule30.LampStopQuintDigitUp
import Rule30.GridRevisitClockRailParityQuint

/-! Lossless bridges to all five phases. Neither the quotient nor the incoming bit enters the adapter. -/
namespace Rule30.LampStop.Quint.Digit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000


def slots : Nat → Tape → Tape
  | 0,s => s
  | j+1,s => slot (slots j s)

def lower (r : D) (k : Nat) : D := ⟨r.val-k,by omega⟩

variable {x s : Tape} {n i k : Nat} {r : D} {b : Bool}

/-- Move the cut within one digit without borrowing. -/
theorem skip (hn : 2≤n) (h : Ready x n i r b) (d : drop x n=slots k s)
    (l : k≤r.val) :
    Ready (steps x (12*k)) (n+12*k) i (lower r k) b ∧ drop (steps x (12*k)) (n+12*k)=s := by
  induction k generalizing n x r with
  | zero =>
    have e : lower r 0=r := rfl
    rw [e];exact ⟨h,d⟩
  | succ k ih =>
    have nr : r≠0 := by intro e;subst r;simp at l
    obtain ⟨u,v⟩ := down hn h (show drop x n=slot (slots k s) from d) (by omega)
    have z : (r==0)=false := beq_eq_false_iff_ne.mpr nr
    simp only [beat,z,Bool.toNat_false,Nat.sub_zero,Bool.xor_false] at u
    have f : (prev r).val=r.val-1 := by unfold prev; simp; omega
    have g : lower r (k+1)=lower (prev r) k := by
      apply Fin.ext
      change r.val-(k+1)=(prev r).val-k
      omega
    rw [g,show 12*(k+1)=12+12*k by omega,steps_add,←Nat.add_assoc]
    exact ih (by omega) u v (by omega)

def install (r : D) (s : Tape) := Grid.Revisit.ClockRail.Parity.Quint.enter (slots (4-r.val) s)
def release (r : D) (s : Tape) := slots r.val (Grid.Revisit.ClockRail.Parity.Quint.leave s)

theorem start (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=install r s) :
    Ready (steps x (348+12*(4-r.val))) (n+(499+12*(4-r.val))) i r b ∧
    drop (steps x (348+12*(4-r.val))) (n+(499+12*(4-r.val)))=s := by
  obtain ⟨a,e⟩ := Grid.Revisit.ClockRail.Parity.Quint.start hn h d
  have w := skip (by omega) a e (by change 4-r.val≤4; omega)
  rw [show lower 4 (4-r.val)=r from (by decide +kernel : ∀r:D, lower 4 (4-r.val)=r) r] at w
  rw [steps_add,←Nat.add_assoc]
  exact w

theorem finish (hn : 2≤n) (h : Ready x n i r b) (d : drop x n=release r s) :
    Primed (steps x (12*r.val+102)) (n+(12*r.val+147)) pulse (15*i) (Turn.lead (!b)) ∧
    drop (steps x (12*r.val+102)) (n+(12*r.val+147))=s := by
  obtain ⟨a,e⟩ := skip hn h d (Nat.le_refl _)
  rw [show lower r r.val = 0 from (by decide +kernel : ∀r:D, lower r r.val=0) r] at a
  rw [steps_add,←Nat.add_assoc]
  exact Grid.Revisit.ClockRail.Parity.Quint.finish (by omega) a e

end Rule30.LampStop.Quint.Digit
