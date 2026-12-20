import Rule30.TrackSpoolDuoPathResult
import Rule30.LampStopBankDual

/-!
Two live instructions on a single row with a fixed stationary alarm.
The western Wheel circuit and the eastern tape display take copies of the
same original input. They independently compute the same decision pair.
The alarm does not watch the tape displays or take a time parameter.
-/
namespace Rule30.TrackSpool.Duo.Twins.Path.Joint
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop Bank
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
    (q : Fin n) (u v : Twin.Bank)

/-- Align the eastern tail to a fixed absolute phase. -/
def anchor (i j : Nat) :=
  let r := cut (2*i+1+j)+↑(extent p q (i+j+2))
  r+(-r)%5

def row : Row := fun i =>
  if i<cut (Dual.count u v) then Dual.board p q u v i else
    Path.board p q (anchor p q u.length v.length) (symbols q u v) i

theorem west : Dual.Ready p q u v (row p q u v) := by
  intro i h
  rw [row,if_pos h]

theorem east :
    Path.Ready p q (row p q u v) (anchor p q u.length v.length) (symbols q u v) := by
  intro i h
  rw [row,if_neg]
  rw [size] at h
  unfold anchor at h
  unfold Dual.count
  dsimp only at h
  omega

theorem exterior :
    (∃j,HiddenTile.Restart.Past (row p q u v) j) ∧
    ∀i,anchor p q u.length v.length<i → row p q u v i=Pulse.base 0 i := by
  obtain ⟨j,g⟩ := (Dual.exterior p q u v).1
  constructor
  · refine ⟨min j (cut (Dual.count u v)),?_⟩
    intro i h
    exact (west p q u v i (by omega)).trans (g i (by omega))
  intro i h
  rw [(east p q u v).east i h,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold anchor
  dsimp only
  omega

variable {u v}

/-- The displayed binary tapes, matching raw decisions and one all-time
stationary alarm. The two decisions are recomputed on each panel return.
The detector tests whether the PC after the second instruction is stopped. -/
theorem two (a : Twin.Fit s u) (b : Twin.Fit s v)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    let x := row p s.pc u v
    let z := anchor p s.pc u.length v.length
    let m := Dual.count u v
    let r := (symbols s.pc u v).length
    Result p s s.pc u v x z ∧
    Pair.read x m=Pair.pairValue p s ∧
    Pair.after p s.pc (Pair.read x m)=(Two.step p (Two.step p s)).pc ∧
    (∀i,let j := Path.date p s.pc r i
        controls p s.pc z r u.length j (run x j) (run x (j+1))=Pair.read x m) ∧
    (∀t,detector.fires (run x t) ↔
      t=Bank.date m ∧ Two.stopped p (Two.step p (Two.step p s))) := by
  have d := east p s.pc u v
  obtain ⟨k,f,g⟩ := Dual.result p s (west p s.pc u v) a b l
  exact ⟨result p s d a b l h,k,f,fun i => (decoded d a l h i).trans k.symm,g⟩

end Rule30.TrackSpool.Duo.Twins.Path.Joint
