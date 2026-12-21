import Rule30.LampStopCarrier29RimCode

/-! One fixed pair of periodic exteriors, including their absolute phases.
The only adjustment is constant slots at the end of the finite word. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def Fixed (x : Row) (n m : Nat) :=
  (∀i≤(1:Int),x i=anchored false (List.replicate n false) i) ∧
  ∀i : Int,19≤i+origin (List.replicate n false) → 19≤i+origin (List.replicate m false) →
    x i=anchored false (List.replicate n false) i

theorem left (fire : Bool) (w : List Bool) (j : Int) (l : j≤1) :
    anchored fire w j=field (phase w) (1-j).toNat := by
  rw [anchored,install,if_pos (by unfold origin;omega),
      show (-(j+origin w)-↑(mouth w)).toNat=(1-j).toNat by unfold origin;omega]

theorem right (fire : Bool) (w : List Bool) (j : Int) (l : 19≤j+origin w) :
    anchored fire w j=Carrier29.east 0 (j+origin w+1).toNat := by
  rw [anchored,earlier _ _ _ (by omega),board,if_pos (by omega),
      Carrier29.tip,if_neg (by omega)]

theorem periodLeft (fire : Bool) (w : List Bool) (j : Int) (l : j≤1) :
    anchored fire w (j-16994)=anchored fire w j := by
  rw [anchored,anchored,show j-16994+origin w=j+origin w-16994 by omega]
  exact (cells fire w).period _ (by unfold origin;omega)

theorem periodRight (fire : Bool) (w : List Bool) (j : Int) (l : 19≤j+origin w) :
    anchored fire w (j+35)=anchored fire w j := by
  rw [anchored,anchored,earlier _ _ _ (by omega),earlier _ _ _ (by omega),
      show j+35+origin w=j+origin w+35 by omega,Carrier29.east_period _ _ _ l]

theorem boundary (w : List Bool) : origin w= -5413-715*(w.length:Int) := by
  unfold origin mouth gate port
  rw [size]
  omega

theorem exterior (fire : Bool) (w : List Bool) (n : Nat) (l : w.length%203=n%203) :
    Fixed (anchored fire w) n w.length := by
  constructor
  · intro i q
    rw [left _ _ _ q,left _ _ _ q]
    have h : phase w=phase (List.replicate n false) := by
      unfold phase align base
      rw [size,size,List.length_replicate]
      omega
    rw [h]
  intro i f a
  have u : origin (List.replicate w.length false)=origin w := by
    rw [boundary,boundary,List.length_replicate]
  rw [u] at a
  rw [right _ _ _ a,right _ _ _ f,Carrier29.east,Carrier29.east]
  have e : (i+origin w+1).toNat%35=(i+origin (List.replicate n false)+1).toNat%35 := by
    rw [boundary,boundary,List.length_replicate] at *
    omega
  rw [e]

def fill (w : List Bool) (n : Nat) := w ++ List.replicate ((n-w.length%n)%n) false

theorem fill_size (w : List Bool) (n : Nat) (l : 0<n) :
    (fill w n).length%n=0 ∧ (fill w n).length<w.length+n := by
  rw [fill,List.length_append,List.length_replicate]
  have m := Nat.mod_lt w.length l
  have e := Nat.mod_lt (n-w.length%n) l
  constructor
  · rw [Nat.add_mod_mod,←Nat.mod_add_mod,
      Nat.add_sub_of_le (by omega),Nat.mod_self]
  omega

theorem fill_count (w : List Bool) (n : Nat) : (fill w n).count true=w.count true := by
  simp [fill,List.count_replicate]

def double (w : List Bool) := fill (copies 2 w) 1015

theorem double_bg (fire : Bool) (w : List Bool) :
    Fixed (anchored fire (double w)) 0 (double w).length := by
  apply exterior
  have h := (fill_size (copies 2 w) 1015 (by decide)).1
  unfold double
  omega

theorem double_value (w : List Bool) :
    let v := double w
    decode 0 (position v) (run (anchored true v) (reportAt v) (-↑(position v)))=
      w.count true%70 := by
  apply result (n:=0)
  · have h := (fill_size (copies 2 w) 1015 (by decide)).1
    unfold double
    omega
  rw [double,fill_count,tally]

end Rule30.LampStop.Carrier29.Rim
