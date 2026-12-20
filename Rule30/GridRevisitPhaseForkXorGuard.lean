import Rule30.GridRevisitPhaseForkXorOrbit

/-!
Recognize a register instruction locally. The guard depends on 6,116
consecutive cells, including the newly generated bit. It entails the
conditional arm and the next tap for every surrounding configuration.
No index or expected time occurs in the guard.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Fir (view)
open TagRelay.Sixteen

def Guard (x : Row) (j : Int) (d b : Bool) :=
  Tap.Core x j d ∧ Tail x j 531 b ∧ Cold x (j-4317) 603 [true]
def Region (x y : Row) (j : Int) := ∀i,j-5511≤i → i<j+605 → x i=y i
def ray (n : Nat) : Int := -1194-5511*↑n

variable {x y : Row} {j : Int} {d b : Bool} {q w f : Bits} {k t : Nat}

theorem Live.guard (h : Live x j d f) : Guard x j d (f 0) := by
  have w' := (h.2.2 0).1
  simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at w'
  exact ⟨h.1,h.2.1,w'⟩

theorem Guard.write (h : Guard x j d b) (c : Bool) :
    Guard (put x (j+519) c) j c b := by
  refine ⟨h.1.write c,h.2.1.congr ?_,h.2.2.congr ?_⟩ <;>
    intro i l <;> rw [put,if_neg (by omega)]

private theorem core_local (h : Tap.Core x j d) (l : Region x y j) : Tap.Core y j d := by
  obtain ⟨s,h⟩ := h
  have u : Tap.room s+6≤605 := by cases s <;> decide
  refine ⟨s,⟨?_,?_⟩⟩
  · intro i v
    rw [view,←l _ (by omega) (by omega)]
    exact h.fixed i v
  have e : Ending.ending (view y j) (Tap.room s)=Ending.ending (view x j) (Tap.room s) := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<6
    · have a := Ending.ending.has (view y j) (Tap.room s) i g
      have v := Ending.ending.has (view x j) (Tap.room s) i g
      rw [a,v,view,view,l _ (by omega) (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Ending.ending (view y j) (Tap.room s)).isLt
      (show 64≤2^i from Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤i by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Ending.ending (view x j) (Tap.room s)).isLt
      (show 64≤2^i from Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤i by omega)))]
  rw [e]
  exact h.openEnd

theorem Guard.locality (h : Guard x j d b) (l : Region x y j) : Guard y j d b := by
  refine ⟨core_local h.1 l,⟨?_,?_⟩,⟨?_,trivial⟩⟩
  · intro i u
    rw [←l _ (by omega) (by omega)]
    exact h.2.1.1 _ u
  · intro i u
    have m : width pad=738 := rfl
    rw [←l _ (by omega) (by omega)]
    exact h.2.1.2 _ u
  intro i u
  have m : span true=1194 := rfl
  rw [←l _ (by omega) (by omega)]
  exact h.2.2.1 _ u

theorem Guard.step (h : Guard x j d b) :
    x (j+519)=d ∧ frame x 383 j=(!d) ∧
    Tap.Core (frame x (period d)) (j-5511) (d ^^ b) := by
  have a := h.2.1.send h.1
  have z := (Fetch.sample a h.2.2).1
  rw [show period d-500+500=period d by unfold period;omega,
    show j-4317-1194=j-5511 by omega] at z
  refine ⟨h.1.raw,?_,z⟩
  have u := Fetch.after_tap h.1
  cases d with
  | false =>
    obtain ⟨v,w',g⟩ := (u.1 383 (by decide)).small
    have e : ∀a : Fin 4, eff a.val=pair (531+383) → a.val.testBit 0=true := by decide
    have y' := w' 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at y'
    exact y'.trans (e v g)
  | true =>
    have v := u.2.1 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at v
    exact v.trans (by decide)

theorem first_guard (w f : Bits) (h : Delay.Latch.First q k) (n : Nat) :
    Guard (frame (machine q w f) (time k (w k) f n)) (ray n)
      (value (w k) f n) (f n) := by
  have z := ((begin w f h).iterate n).guard
  rw [←Ruler.add,show drop f n 0=f n by simp [drop]] at z
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
