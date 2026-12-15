import Rule30.DoubleTapePentStream
import Rule30.PacketSpatialEncode

/-!
Compute a single finite encoding for any ultimately periodic loop
stream. Every initial state uses the same exterior and the same
patch interval. The loop state is never needed to find the period.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Stream
open Diagonal.Packets.Spatial (determines Determined cut)
open Ruler

def Repeats (p : Stream) (n r : Nat) :=
  0<r ∧ ∀ i, n≤i → p (i+r)=p i

def compile (p : Stream) (n r : Nat) (initial : List Bool → State) : Encoding :=
  let t := clock p (n+r)
  Diagonal.Packets.Spatial.encode (input p 0) (2+t) (2*t) 44 (fun w => input p (initial w))

variable {p : Stream} {n r : Nat}

theorem Repeats.determined (h : Repeats p n r) (s : State) :
    Determined (input p s) (-1-↑(2+clock p (n+r):Nat)) (2*clock p (n+r)) := by
  have e := later p n r
  have b := h.1
  apply determines (s:=clock p n) (d:=clock p (n+r)-clock p n) (by omega) (by omega)
  intro j lo
  let i := j+clock p (n+r)+2
  have l : i<0 := by unfold i;omega
  have a := (execute p s (n+r)).1.1 i l
  have c := (execute p s n).1.1 i l
  rw [repeated h.2,shift] at a
  rw [shift] at c
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,
    show j+↑(clock p (n+r))=i+ -2 by unfold i;omega,
    show j+↑(clock p (n+r)-clock p n:Nat)+↑(clock p n)=i+ -2 by unfold i;omega,a,c]

theorem Repeats.built (h : Repeats p n r) (initial : List Bool → State) (w : List Bool) :
    (compile p n r initial).row w=input p (initial w) := by
  have a := h.determined 0
  funext j
  rw [Encoding.row]
  simp only [compile,Diagonal.Packets.Spatial.encode,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn]
  split
  · rename_i l
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    let b := cut (input p 0) (2+clock p (n+r)) (2*clock p (n+r))
    have bound : 2≤b := by unfold b cut;omega
    change j< -↑b at l
    rw [a.reduce,show (-1:Int)-↑(b+(-↑b-j-1).toNat)=j by omega]
    exact exterior p 0 (initial w) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  split
  · congr 1;omega
  rw [blank _ _ _ (by omega)]
  simp [Period.read]

theorem budget (p : Stream) (n r : Nat) (initial : List Bool → State) (w : List Bool) :
    let a := compile p n r initial
    let t := clock p (n+r)
    (a.data w).length+a.left.bits.length≤2+t+44+2^(2*t) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

theorem Repeats.run (h : Repeats p n r) (initial : List Bool → State) (w : List Bool)
    (i : Nat) :
    let x := Rule30.run ((compile p n r initial).row w) (clock p i)
    Ready p i x (state p (initial w) i) ∧ (p i).Trace x (state p (initial w) i) := by
  rw [h.built]
  exact execute _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Stream
