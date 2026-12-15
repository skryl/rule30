import Rule30.HiddenTileLarchWake

/-! The earlier physical Queue result selects the wake epoch.
The receiver itself is independent of the transmitter distance. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Difference.Pivot.Port (Card)
open Yew (ray stride ticks delay outlet Armed fixed panel)
open Elm (length payload wall)

def span (w k : Nat) := beat w*(k+1)-3
def epoch (k : Nat) (b : Bool) := (if b then 369 else 470)*(k+1)
def mount (n : Nat) : Row := fun i =>
  if i<ray n then pending (i-(ray n+1)) else wall i
def Sent (x : Row) (b : Bool) (w k : Nat) :=
  (∀i,ray (span w k)+1-↑w≤i → i<0 → x i=mount (span w k) i) ∧
  Strip x 0 (length b) (payload b)
def receiver (x : Row) (w k : Nat) := view x (ray (span w k)+1)

variable {x : Row} {b : Bool} {w k : Nat}

theorem span.eq (w k : Nat) : span w k+3=beat w*(k+1) := by
  unfold span beat
  rw [Nat.mul_assoc]
  have a : 0<2^w*(k+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  omega

theorem timing (w k : Nat) (b : Bool) : Yew.delay (span w k) b=trial w (epoch k b) := by
  have e := span.eq w k
  unfold Yew.delay trial epoch
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    rw [←Nat.mul_assoc,Nat.mul_comm (beat w),Nat.mul_assoc] <;> omega

theorem aligned (w k t : Nat) (i : Int) :
    stock (63+t) (ray (span w k)+1+i)=phase t i := by
  have a := span.eq w k
  unfold beat at a
  rw [Nat.mul_assoc] at a
  rw [phase,stock,stock]
  exact bit.same (by unfold ray;omega)

theorem Sent.ready (g : Sent x b w k) : Ready (receiver x w k) w := by
  intro i l h
  rw [receiver,view,g.1 _ (by omega) (by unfold ray;omega),
    mount,if_pos (by omega),show ray (span w k)+1+i-(ray (span w k)+1)=i by omega]

theorem Sent.cross (g : Sent x b w k) (p : 1≤w) :
    Approach (receiver x w k) b (trial w (epoch k b)) := by
  let n := span w k
  have a : Armed x b n 0 Yew.blank := by
    refine ⟨?_,g.2⟩
    intro i l h
    rw [g.1 i (by unfold n at *;omega) h,mount,fixed,if_neg (by unfold n at *;omega)]
    rw [if_neg (by unfold n at *;omega)]
  have z := a.clasp
  rw [←timing,receiver]
  constructor
  · intro u l i lo h
    rw [←Yew.shift,view,←aligned w k u i]
    rcases show i= -1 ∨ i=0 by omega with rfl|rfl
    · have e := z.1 u l ⟨0,by decide⟩
      dsimp only at e
      rw [Int.natCast_zero,Int.add_zero] at e
      rw [show ray (span w k)+1+-1=ray (span w k) by omega]
      exact e
    rw [Int.add_zero]
    exact z.1 u l ⟨1,by decide⟩
  rw [←Yew.shift,view,view,show ray (span w k)+1+-1=ray (span w k) by omega,Int.add_zero]
  exact ⟨z.2.1,z.2.2.1⟩

end Rule30.HiddenTile.Larch
