import Rule30.TrackFlagGuard

/-! A one-cell all-tick flag for a single interval. The row keeps the
entire common CM2 prefix, followed by a marker in a finite zero gap
and then one complete literal input. The path does not use the marker
position, the input length or the history. -/
namespace Rule30.TrackFlag.Mask
open Fixed (commonTape commonLength)
open TrackBeacon (Word)
open Schedule (period)
open Rotor.Front.Pair.Compass.Pulse (hold dark)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000

def zero (n : Nat) : Word := List.replicate n false
def packet (l : Nat) (u : Word) : Word := zero (8*l) ++ true :: (zero (4*l) ++ u)
def rig (q : Nat) (b : Bool) (l : Nat) (u : Word) :=
  scheduled q b commonTape (packet l u)
def tip (l : Nat) : Int := 2111083+↑(8*l:Nat)

variable (q : Nat) (b : Bool) (l : Nat) (u : Word)

theorem read (j : Nat) : (rig q b l u).x (2111083+↑j)=
    ((packet l u++[true])[j]?).getD false := by
  rw [show (2111083:Int)+↑j=13243+↑(commonTape.length+j:Nat) by have := commonLength;omega]
  rw [show (rig q b l u).x=arranged q b commonTape (packet l u) from rfl,
    readAt,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem west (i : Int) (a : 2111083≤i) (h : i<tip l) : (rig q b l u).x i=false := by
  let j := (i-2111083).toNat
  have e : j<(zero (8*l)).length := by rw [zero,List.length_replicate];unfold j;unfold tip at h;omega
  rw [show i=2111083+↑j by unfold j;omega,read,packet,List.append_assoc,
    List.getElem?_append_left e,zero,List.getElem?_replicate,if_pos (by rw [zero,List.length_replicate] at e;exact e)]
  rfl

theorem lamp : (rig q b l u).x (tip l)=true := by
  rw [tip,read,packet,List.append_assoc,zero,List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,Nat.sub_self]
  rfl

theorem east (i : Int) (a : tip l<i) (h : i≤tip l+↑(4*l:Nat)) : (rig q b l u).x i=false := by
  let j := (i-2111083).toNat
  have e : 8*l<j ∧ j≤12*l := by unfold j;unfold tip at a h;omega
  rw [show i=2111083+↑j by unfold j;omega,read,packet,List.append_assoc,zero,
    List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate,
    List.cons_append,show j-8*l=j-8*l-1+1 by omega,List.getElem?_cons_succ,List.append_assoc,
    List.getElem?_append_left (by rw [zero,List.length_replicate];omega),
    zero,List.getElem?_replicate,if_pos (by omega)]
  rfl

theorem literal (j : Nat) (a : j<u.length) :
    (rig q b l u).x (2111084+↑(12*l+j:Nat))=u[j] := by
  rw [show (2111084:Int)+↑(12*l+j:Nat)=2111083+↑(12*l+j+1:Nat) by omega,read,
    packet,List.append_assoc,zero,List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,List.cons_append,show 12*l+j+1-8*l=4*l+j+1 by omega,List.getElem?_cons_succ,
    List.append_assoc,zero,List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_append_left a,List.getElem?_eq_getElem a]
  rfl

theorem endAt : (rig q b l u).d=2111084+12*l+u.length := by
  change 13243+commonTape.length+(packet l u).length=_
  simp only [packet,List.length_append,List.length_cons,zero,List.length_replicate,commonLength]
  omega

end Rule30.TrackFlag.Mask
