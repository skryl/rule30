import Rule30.TrackLyricWestExample
import Rule30.TrackLyricWestShadowCM

/-! On the two-rule panel 0,10 the loop 11 and the terminating tape 1
have exactly equal entire moving rows at q=9 and q=57 respectively.
The two live photos have equal bits up to and including their first
nonzero pair. Only the latter appointment has genuine ancestry. -/
namespace Rule30.TrackLyric.West.Shadow
open Rotor.Front.Pair.Compass
open Example (p x y)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1750

theorem live : 57+(Queue.body [true]+1)=scale 2 [] := rfl
theorem fake : 9+(Queue.body [true,true]+1)=scale 2 [] := rfl

theorem rows : Ruler.frame x (period p*57)=Ruler.frame y (period p*9) :=
  (aligned p live).trans (aligned p fake).symm

theorem inside : Slots.span p 9≤Slots.span p 57 := by
  unfold Slots.span
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have e : 10≤58 := by decide
  exact Nat.succ_le_succ ((Nat.le_log2 (by decide : 58≠0)).mpr
    (Nat.le_trans ((Nat.le_log2 (by decide : 10≠0)).mp (Nat.le_refl _)) e))

theorem both (i : Nat) (l : i<Slots.span p 9) :
    Slots.pair p (Slots.signal p x) 57 i true=Slots.pair p (Slots.signal p y) 9 i true :=
  (Slots.value p live (Nat.lt_of_lt_of_le l inside) true).trans (Slots.value p fake l true).symm

theorem arrived : Slots.start p (Slots.signal p x) 57 true := by
  have b := Slots.kickoff p [] (by decide)
  have e : line p [true] 1=[false] := rfl
  obtain ⟨t,o,_,_,a⟩ := Slots.step b (by simp) e
  have h := (West.measured o).2
  rw [show line p [true] (1+1)=[] from rfl] at h
  have d : t/period p=57 := Nat.add_right_cancel (h.trans live.symm)
  rw [d] at a
  exact a

theorem compare : ∃i,i<Slots.span p 9 ∧
    (∀j,j<i → Slots.pair p (Slots.signal p y) 9 j true=(false,false)) ∧
    Slots.pair p (Slots.signal p y) 9 i true=(true,false) ∧
    Slots.rings p (Slots.signal p x) (Slots.date p 57 i 5) ∧
    ¬Slots.rings p (Slots.signal p y) (Slots.date p 9 i 5) := by
  obtain ⟨i,l,e,c⟩ := Slots.stopColumn p fake true
  have r : Slots.legal [true] 57 := ⟨2,[],live⟩
  have reached (j : Nat) (a : j≤i) :
      Slots.reach p (Slots.signal p x) (Slots.exponent p 57 j (Slots.stage true)) := by
    induction j with
    | zero => exact arrived
    | succ j ih =>
      exact Slots.onward r (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a l) inside)
        (ih (by omega)) ((both j (Nat.lt_trans a l)).trans (c j a))
  have b := Nat.lt_of_lt_of_le l inside
  have f : Slots.pair p (Slots.signal p x) 57 i true=(true,false) := (both i l).trans e
  obtain ⟨a,h⟩ := Slots.inspected r b (reached i (Nat.le_refl _)) f
  refine ⟨i,l,c,e,?_,Example.no _⟩
  have z : Slots.second true false=5 := rfl
  unfold Slots.reach at a
  rw [z,Slots.atDate b (by decide)] at a h
  refine ⟨Slots.test.mpr ?_,?_⟩
  · rw [a,Slots.atDate b (by decide)]
  rw [a,h,Slots.alarm,(Slots.six 57 i (by decide : 5<8) p).1]
  rfl

end Rule30.TrackLyric.West.Shadow
