import Rule30.PentaEqualLate

/-! The later surviving echo remains an ordinary unedited one.
The diagnostic changes only a finite spatial interval. -/
namespace Rule30.Penta.Equal.Retry.Late
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
open Echo.Delay (spread offset Repeats)
open Pin.Passage (Verdict pair)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 500000
variable {x y w b : Bool}

def release (n : Nat) (x y w b : Bool) :=
  Echo.cut (row n x y) (date n x y) 2048 (site n x y) w b

theorem before (n : Nat) (x y w b : Bool) (t : Nat) (l : t<date n x y+2048) :
    trial n x y w b t=run (row n x y) t 2 := by
  rw [trial,Echo.film,if_pos l]

theorem support (n : Nat) (x y w b : Bool) (j : Int)
    (l : j<site n x y-2048 ∨ site n x y+2048<j) :
    release n x y w b j=run (row n x y) (date n x y+2048) j := by
  rcases l with p|p
  · exact Echo.farWest _ _ _ _ _ _ (by omega)
  exact Echo.east _ _ _ _ _ _ (by omega)

theorem readEcho (n : Nat) (h : (x || y)=true) (w b : Bool) :
    release n x y w b (site n x y+2048)=b := by
  have r : run (row n x y) (date n x y+2048) (site n x y+2048)=true := arrive n h 1
  exact Echo.ray w b r

theorem repair (n : Nat) (h : (x || y)=true) :
    (∀j≥site n x y+2048, release n x y false true j=run (row n x y) (date n x y+2048) j) ∧
    (∀j,j≠site n x y+2048 → release n x y false true j=release n x y false false j) ∧
    release n x y false true (site n x y+2048)=true ∧
    release n x y false false (site n x y+2048)=false ∧
    ((∃t,pair (trial n x y false true) t) ↔ ¬∃t,pair (trial n x y false false) t) := by
  refine ⟨fun j l => ?_,fun j l => ?_,readEcho n h false true,readEcho n h false false,?_⟩
  · rw [release,Echo.cut,if_neg (by omega)]
    rfl
  · by_cases z : j<site n x y+2048
    · rw [release,release,Echo.wake _ _ _ _ _ (by omega),Echo.wake _ _ _ _ _ (by omega)]
    rw [support _ _ _ _ _ _ (by omega),support _ _ _ _ _ _ (by omega)]
  rw [delivered n h (by decide),bothLost n h]
  exact ⟨fun p q => q p,Classical.byContradiction⟩

theorem redundant (n : Nat) (h : (x || y)=true) :
    Verdict (trial n x y true true) (x==y) (due n) ∧
    Verdict (trial n x y true false) (x==y) (due n) ∧
    Verdict (trial n x y false true) (x==y) (due n) ∧
    Verdict (trial n x y false false) (x != y) (due n) :=
  ⟨report _ _ _ _ _ (.inl h),report _ _ _ _ _ (.inl h),
    report _ _ _ _ _ (.inl h),report _ _ _ _ _ (.inl h)⟩

theorem unlimited (m : Nat) :
    ∃n,∀x y : Bool,(x || y)=true →
      m<date n x y ∧
      run (row n x y) (date n x y+2048) (site n x y+2048)=true ∧
      ((∃t,pair (trial n x y false true) t) ↔ Halts CTS.next CTS.halted (initial x y)) ∧
      ((∃t,pair (trial n x y false false) t) ↔ ¬Halts CTS.next CTS.halted (initial x y)) := by
  refine ⟨m+1,fun x y h => ?_⟩
  exact ⟨by unfold date wait;omega,arrive _ h 1,delivered _ h (by decide),bothLost _ h⟩

end Rule30.Penta.Equal.Retry.Late
