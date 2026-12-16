import Rule30.CouplerSurgeReceiver

/-! The whole arming interval also works on the diagnostic
copy. A single change at first clearance vetoes every later
receipt throughout the allowed arming window. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}

open CopperGuard (Knock FirstRight)
open Weave.Counter (Program)

theorem safe (f : Fires P u j false) (n : Nat) :
    ClearFor (cut P u j n) (station P u j n) (lag P j) := by
  obtain ⟨v,h⟩ := clearFor f n
  have d := phase P j
  have e := ((plate P).geometry (rank j)).2.1
  have l (i : Nat) (s : Int) (y : i<lag P j) (t : station P u j n≤s) :
      run (cut P u j n) i s=run (rail P u j n) i s := by
    apply ((changed P u j n).after i).2
    change (plate P).tap (rank j)+_+_<_
    unfold station start lag at *
    omega
  refine ⟨?_,?_,?_⟩
  · intro i y
    rw [l i _ y (by omega)]
    exact v i y
  · rw [l _ _ (by omega) (by omega)]
    exact h.1
  intro i y
  rw [l i _ (by omega) (by omega)]
  exact h.2 i y

theorem shut (f : Fires P u j false) (n a : Nat) (l : a≤j) :
    ¬Knock (run (cut P u j n) a) (station P u j n) :=
  mt (verdict (Nat.lt_of_le_of_lt l (phase P j)) (safe f n)).mp (quietAfter f n)

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem armed :
    (∃i n a, selected (Beacon.raw p z) i ∧ a≤index i ∧
      Knock (run (rail Track.Twin.Fixed.P (Beacon.raw p z) (index i) n) a)
        (station Track.Twin.Fixed.P (Beacon.raw p z) (index i) n))
      ↔ Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · rintro ⟨i,n,a,s,l,g⟩
    apply Classical.byContradiction
    intro d
    have f := (silent p z d i s).1
    exact Bool.false_ne_true ((waits f n a l).mp g).symm
  intro d
  obtain ⟨i,s,f⟩ := sender p z d
  exact ⟨i,0,0,s,Nat.zero_le _,(waits f.fires 0 0 (Nat.zero_le _)).mpr rfl⟩

end Rule30.Coupler.Surge
