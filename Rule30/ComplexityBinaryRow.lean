import Rule30.ComplexityBinaryCode

/-!
Cell addressing of the entire binary row. Address j runs from
east to west, so its physical site is -j. The raw pin is at
residue 6591 modulo 9586. A fixed zero field finishes the test.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

namespace Patch
variable {n j : Nat} {v : List Bool} {f : Nat → Bool}

def cell (n : Nat) (f : Nat → Bool) (j : Nat) : Bool :=
  if j<36 then Finger.board [] (-↑j)
  else if 36+9586*(n+1)≤j then false
  else if j%9586=6591 then (if j<9586*n then f (j/9586) else false)
  else Switch.load (Finger.block false) Switch.zero ((j+9550)%9586)

theorem pin (l : j<n) (f : Nat → Bool) :
    cell n f (6591+9586*j)=f j := by
  rw [cell,if_neg (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega),
    show (6591+9586*j)/9586=j by omega]

theorem inField (w : List Bool) (p r : Nat) (h : p<w.length) (l : r<9586) :
    Finger.board w (-↑(36+9586*p+r:Nat))=
      if r=6555 then w[p] else Switch.load (Finger.block false) Switch.zero r := by
  have a := Finger.segment (w.take p) (w.drop (p+1)) w[p] r l
  rw [List.length_take,Nat.min_eq_left (by omega),←List.drop_eq_getElem_cons h,
      List.take_append_drop] at a
  exact a

def Prints (f : Nat → Bool) (v : List Bool) := ∀i (l : i<v.length), f i=v[i]

theorem all (h : Prints f v) (j : Nat) :
    cell v.length f j=Finger.board (v++[false]) (-↑j) := by
  rw [cell]
  split
  · exact (Finger.header_fixed _ _ (by omega)).symm
  split
  · exact (Finger.outside _ _ (by rw [List.length_append,List.length_singleton];omega)).symm
  let p := (j-36)/9586
  let r := (j-36)%9586
  have l : p<(v++[false]).length := by
    rw [List.length_append,List.length_singleton];unfold p;omega
  have d := inField (v++[false]) p r l (by unfold r;omega)
  rw [show 36+9586*p+r=j by unfold p r;omega] at d
  rw [d]
  unfold p r
  split
  next a =>
    rw [if_pos (show (j-36)%9586=6555 by omega)]
    split
    next b =>
      rw [List.getElem_append_left (by omega),show j/9586=(j-36)/9586 by omega]
      exact h _ (by omega)
    rw [List.getElem_append_right (by omega)]
    simp only [show (j-36)/9586-v.length=0 by omega, List.getElem_cons_zero]
  rw [if_neg (by omega),show (j+9550)%9586=(j-36)%9586 by omega]

def row (m : Nat) (g : Nat → Bool) : Row := fun z =>
  if 0<z ∨ 2^(m+15)≤(-z).toNat then false else g (-z).toNat

theorem fits (m : Nat) : 36+9586*(2^m+1)≤2^(m+15) := by
  have h : 0<2^m := Nat.two_pow_pos m
  rw [Nat.pow_add,show 2^15=32768 by decide]
  omega

theorem generate {g : Nat → Bool} (h : Prints f v) (e : v.length=2^m)
    (a : ∀j<2^(m+15),g j=cell (2^m) f j) :
    row m g=Finger.board (v++[false]) := by
  funext z
  rw [row]
  split
  · exact (Finger.outside _ _ (by
      rw [List.length_append,List.length_singleton,e];have := fits m;omega)).symm
  rw [a _ (by omega),←e,all h,show -↑(-z).toNat=z by omega]

def atSite (m : Nat) : Int := -23-2806*↑(2^m+1:Nat)

theorem prediction {g : Nat → Bool} (h : Prints f v) (e : v.length=2^m)
    (a : ∀j<2^(m+15),g j=cell (2^m) f j) :
    Rule30.run (row m g) (clock (2^m)) (atSite m)=
      decide (Finger.result (v++[false]) 2=2) := by
  have b := timed v
  rw [raw,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero,Finger.point,Finger.ticks,
      List.length_append,List.length_singleton,e] at b
  rw [generate h e a,show atSite m=↑(12+6780*(2^m+1):Nat)-↑(35+9586*(2^m+1):Nat)
    by unfold atSite;omega]
  exact b

end Patch
end Rule30.Complexity.Packed.Binary
