import Rule30.CompassBellCrestTempoFieldCarryChimeEncoding

/-! No smaller period works, even if an arbitrary initial segment
of either edited or unedited column is discarded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile

theorem foundSwitch (w : Word) (s : Bool) (i : Nat) :
    Oak.found (run (switched w s)) (Recur.anchor (w.length+i)+45) ↔
      play (root w^^s) i=true := by
  rw [switched,(independent _ _).read]
  have h (k : Nat) : Recur.anchor (w.length+i)+45=Recur.anchor k+45 ↔ k=w.length+i :=
    by unfold Recur.anchor period;omega
  simp only [h,exists_eq_left,emits,turned,choice]
  unfold play
  split <;> cases root w <;> cases s <;> decide

theorem shiftPlay (w : Word) (s : Bool) (l d : Nat)
    (h : ∀t,l≤t → sensor w s (t+d)=sensor w s t)
    {i : Nat} (g : l≤i) (q : play (root w^^s) i=true) :
    ∃j,period*i+d=period*j ∧ play (root w^^s) j=true := by
  let t := Recur.anchor (w.length+i)+45
  have v := (foundSwitch w s i).mpr q
  have e : Oak.found (run (switched w s)) (t+d) := by
    intro r hr
    rw [show t+d+r=t+r+d by omega]
    exact (h _ (by unfold t Recur.anchor period;omega)).trans (v r hr)
  have r := (activated (menu w) s).1.signals
  obtain ⟨k,p,_⟩ := (r.read).mp e
  have u : w.length≤k := by unfold t Recur.anchor period at p;omega
  refine ⟨k-w.length,by unfold t Recur.anchor period at p;unfold period;omega,?_⟩
  rw [←foundSwitch,Nat.add_sub_of_le u,←p]
  exact e

theorem exactPeriod (w : Word) (s : Bool) (l d : Nat) (p : 0<d)
    (h : ∀t,l≤t → sensor w s (t+d)=sensor w s t) : 447663≤d := by
  cases g : root w^^s
  · obtain ⟨i,u,r⟩ := shiftPlay w s l d h (i:=3*l+1) (by omega)
      (by rw [g,play,if_pos (by omega)];rfl)
    rw [g,play] at r
    unfold period at u
    split at r <;> first | contradiction | omega
  obtain ⟨i,u,r⟩ := shiftPlay w s l d h (i:=3*l) (by omega)
    (by rw [g,play,if_neg (by omega)])
  obtain ⟨j,v,q⟩ := shiftPlay w s l d h (i:=3*l+2) (by omega)
    (by rw [g,play,if_neg (by omega)])
  rw [g,play] at r q
  unfold period at u v
  split at r <;> split at q <;> first | contradiction | omega

theorem exactEdit (w : Word) (k l d : Nat) (e f : Bool) (p : 0<d)
    (h : ∀t,l≤t → Recur.trace (seed w) k e f (t+d) Oak.station=
      Recur.trace (seed w) k e f t Oak.station) : 447663≤d := by
  apply exactPeriod w (e^^f) (period*k+l) d p
  intro t ht
  rw [←adopt _ k _ _ _ (by omega),←adopt _ k _ _ _ (by omega)]
  exact h _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
