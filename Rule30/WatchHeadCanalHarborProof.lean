import Rule30.WatchHeadCanalHarborBoard

/-! Check the packed evolution against ordinary infinite Rule 30
with precisely the indicated single-site interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Fast (Top)
open Flare.Retry

namespace Trial
variable (c : Trial)

theorem line_eq (t : Nat) : line t=(Anchor.edge t).toNat := by
  have h : ∀ i : Fin 137,line i.val=(Anchor.edge i.val).toNat := by decide +kernel
  have g := h ⟨t%137,by omega⟩
  dsimp only [line,Anchor.edge,Quick.Seven.Library.Steer.base] at g ⊢
  rwa [Nat.mod_mod,show ((-11-25*↑(t%137:Nat)):Int)%137=(-11-25*↑t)%137 by omega] at g

private theorem alter {x : Row} {z : Nat} (h : Top x (-10) z) (i : Nat) (p : Bool) :
    Top (changeCell x i p) (-10) (z ^^^ (if p then 2^(i+10) else 0)) := by
  cases p with
  | false => simpa [changeCell] using h
  | true =>
    intro j
    rw [changeCell,if_pos rfl,if_pos rfl,Flare.Copy.flip,h j,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]

set_option exponentiation.threshold 1024 in
theorem advance {t z : Nat} (h : Top (c.history t) (-10) z) :
    Top (c.history (t+1)) (-10) (c.next t z) := by
  have v := Anchor.Duet.nextTop (c.wind t) h
  rw [history,revise,next,line_eq]
  split
  · rw [east,←Nat.xor_assoc]
    exact alter (alter v _ _) _ _
  exact v

theorem through {k d z : Nat} (h : Top (c.history d) (-10) z)
    (g : c.scan k d z=true) (t : Nat) (lo : d≤t) (hi : t<d+k) :
    ∃y,Top (c.history t) (-10) y ∧ c.good t y=true := by
  induction k generalizing d z with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at g
    by_cases e : t=d
    · subst t
      exact ⟨_,h,g.1⟩
    exact ih (c.advance h) g.2 (by omega) (by omega)

end Trial
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
