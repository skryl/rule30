import Rule30.CompassBellCrestTempoFieldCarryCarolIssued

/-! Finite tapes use finite patches between two fixed period-533 exteriors. All slots beyond the literal controls are unaltered periods with real zero jobs. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Flare.Carry
open Canal.Compare (slab)

def last (w : Word) := writerCount w+w.length
def extent (w : Word) := cut (slot (last w)+1)
def right : Period := ⟨List.ofFn fun i : Fin 533 => slab.testBit i.val,
  by rw [List.length_ofFn];decide⟩
def code : Encoding where
  left := Canal.wall
  right := right
  start _ := 1
  data w := List.ofFn fun i : Fin (extent w).toNat => launch w (1+↑i.val)

variable {n k j : Nat} {w : Word} {i : Int}

theorem outside (l : last w<j) : controls w j=false := by
  rw [controls,if_neg (by unfold last at l;omega)]
  exact Clave.past _ (by unfold last at l;omega)

theorem exceeded (l : slot (last w)<n) : enabled (controls w) n=false := by
  rw [enabled];split
  · exact outside (by unfold slot at *;omega)
  rfl

theorem found (l : cut n<i) (u : n≤k) : n≤locate i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [locate]
    split
    · exact u
    rename_i a
    apply ih
    by_cases e : n=k+1
    · subst n;contradiction
    omega

theorem far (l : extent w<i) : launch w i=base i := by
  have p := Beacon.monotone (Nat.zero_le (slot (last w)+1))
  have a := Beacon.room (slot (last w)+1)
  unfold extent at l
  unfold epoch at a
  have q : slot (last w)<locate i i.toNat := found l (by omega)
  simp [launch,row,if_neg (by omega : ¬i≤cut 0),exceeded q]

theorem exterior (w : Word) (i : Int) (l : extent w<i) :
    right.read ((i-1).toNat-(extent w).toNat)=base i := by
  have a := Beacon.room (slot (last w)+1)
  have p : 0≤extent w := by unfold extent;omega
  have e : ((i-1).toNat-(extent w).toNat)%533=((i-1)%533).toNat := by
    unfold extent cut origin at *
    omega
  simp only [Period.read,right,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,Canal.Compare.base,e]

attribute [local irreducible] extent
theorem installedCode (w : Word) : code.row w=launch w := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i l
    rw [Canal.wall_read,launch,row,if_pos (by change i≤533;omega)]
    have q := intact 0 (1-i-1).toNat
    rw [show origin 0-↑(1-i-1).toNat=i by unfold origin;omega] at q
    exact q.symm
  split
  · rw [show 1+↑(i-1).toNat=i by omega]
  rw [far (by omega : extent w<i)]
  exact exterior w i (by omega)

theorem fits (w : Word) : (code.data w).length=(extent w).toNat := by
  simp [code]

end Rule30.ForwardLoom.Carol
