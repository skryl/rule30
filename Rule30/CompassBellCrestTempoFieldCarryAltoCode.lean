import Rule30.CompassBellCrestTempoFieldCarryAltoBuild

/-! One fixed period-728 exterior and zeros to the right. The finite patch size has a linear bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def exterior : Period := ⟨List.ofFn (fun j : Fin 728 => Mast.west 1 (1+j.val)),
  by rw [List.length_ofFn];decide⟩

def width (t : Nat) := 8724+52*t+((728-(1+52*t+312*(backPhase t/2))%728)%728)
def time (w : Word) := Recur.anchor (Coda.last w 1)
def code : Encoding where
  left := exterior
  right := ⟨[false],by decide⟩
  start w := -↑(width (time w))
  data w := List.ofFn fun i : Fin (width (time w)+2) =>
    row w (-↑(width (time w))+↑i.val)

theorem exterior_read (n : Nat) : exterior.read n=Mast.west 1 (1+n) := by
  simp only [Period.read,exterior,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact Mast.periodic (by omega) (by omega) (by omega)

theorem budget (t : Nat) : 8724+52*t≤width t ∧ width t≤9451+52*t := by
  unfold width;omega

theorem aligned (w : Word) :
    backPhase (time w)=(1+2*(backPhase (time w)/2))%14 := by
  unfold backPhase time Recur.anchor period Coda.last;omega

theorem outside (w : Word) (i : Int) (l : i< -↑(width (time w))) :
    row w i=exterior.read (-↑(width (time w))-i-1).toNat := by
  have g : Base (row w) (time w) := rewind (endpoint w).1
  have h := budget (time w)
  let j := (-8724-i).toNat
  have b := g (1+j) (by unfold j;omega)
  rw [atWest,show (-8723:Int)-↑(1+j:Nat)=i by unfold j;omega,aligned,translated] at b
  rw [b,exterior_read]
  let a := 1+52*time w+312*(backPhase (time w)/2)
  let u := 1+(-↑(width (time w))-i-1).toNat
  have m : (a+(728-a%728)%728)%728=0 := by
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.mod_self]
  apply Mast.periodic (by omega) (by omega)
  rw [show 1+j+312*(backPhase (time w)/2)=u+(a+(728-a%728)%728) by
    clear m;simp only [u,j,a,width] at *;omega,Nat.add_mod,m,Nat.add_zero,Nat.mod_mod]

attribute [local irreducible] width

theorem launch (w : Word) : code.row w=row w := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (outside _ _ (by assumption)).symm
  split
  · rw [show -(↑(width (time w)):Int)+↑(i- -↑(width (time w))).toNat=i by omega]
  have h : 1<i := by omega
  simp [Period.read,row,start,show ¬i<0 by omega,show i≠1 by omega]

theorem cost (w : Word) :
    (code.data w).length≤487021+7759492*(24*w.length+7) := by
  simp only [code,List.length_ofFn]
  have p := budget (time w)
  have q := Duet.size w
  unfold time Recur.anchor period Coda.last at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
