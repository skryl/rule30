import Rule30.TrackSpoolSpindleThreadCause

/-!
Finite support. Beyond the entrance and the single X operand, each
literal packet occupies exactly one 456-site slot disjoint from all
the others. Only the number of packets enters the west preimage.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Rule30.Forward (Op packet)
open HiddenTile.Restart (rewind)
open StripPlan (Part bits)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5400

def space (n : Nat) (ps : List Part) := 549+456*(n+1)+StripPlan.width (outlet::ps)
def strip (w : Nat → Op) (n : Nat) (ps : List Part) (i : Nat) :=
  if i<549 then head.testBit (548-i) else
  let k := i-549
  if k<456*(n+1) then (packet (data w n (k/456))).testBit (455-k%456)
  else rewind tone 0 (60+312*(n+2)) (bits (outlet::ps)) (k-456*(n+1))

def board (b : Bool) (w : Nat → Op) (n : Nat) (ps : List Part) : Row := fun i =>
  if i<549 then
    let k := (548-i).toNat
    if k<space n ps then strip w n ps k else false
  else if i<557 then (letter b).testBit (i-549).toNat else false

def Ready (x : Row) (j : Int) (w : Nat → Op) (n : Nat) (ps : List Part) :=
  ∀i,i<space n ps → x (j+548-↑i)=strip w n ps i

variable {x : Row} {j : Int} {w : Nat → Op} {b : Bool} {n : Nat} {ps : List Part}

theorem Ready.live (z : Ready x j w n ps) (h : X x (j+549) b) : Mounted x j b w n ps := by
  refine ⟨⟨?_,h⟩,?_,?_⟩
  · intro i l
    rw [show j+↑i=j+548-↑(548-i:Nat) by omega,z _ (by unfold space;omega),
      strip,if_pos (by omega),show 548-(548-i)=i by omega]
  · intro k l i r
    let u := 549+(455-i+456*k)
    have v : u-549=455-i+456*k := by unfold u;omega
    have f : (455-i)/456=0 := Nat.div_eq_of_lt (by omega)
    have a := z u (by unfold space u;omega)
    simp only [strip,if_neg (show ¬u<549 by unfold u;omega),v,
      if_pos (show 455-i+456*k<456*(n+1) by omega),Nat.add_mul_div_left _ _ (by decide : 0<456),
      f,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 455-i<456 by omega),
      show 455-(455-i)=i by omega] at a
    rw [show cut j (k+1)+↑i=j+548-↑u by unfold cut u;omega]
    exact a.symm
  intro i l
  let r := 549+(i+456*(n+1))
  have a := z r (by unfold space r;omega)
  simp only [strip,if_neg (show ¬r<549 by unfold r;omega),show r-549=i+456*(n+1) by unfold r;omega,
    if_neg (show ¬i+456*(n+1)<456*(n+1) by omega),Nat.add_sub_cancel] at a
  rw [show cut j (n+1)-1-↑i=j+548-↑r by unfold cut r;omega]
  exact a

theorem installed (b : Bool) (w : Nat → Op) (n : Nat) (ps : List Part) :
    Mounted (board b w n ps) 0 b w n ps := by
  apply Ready.live
  · intro i l
    simp only [board]
    rw [if_pos (by omega),show (548-((0:Int)+548-↑i)).toNat=i by omega,if_pos l]
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),show ((0:Int)+549+↑i-549).toNat=i by omega]

theorem outside (b : Bool) (w : Nat → Op) (n : Nat) (ps : List Part) (i : Int)
    (l : i<549-↑(space n ps) ∨ 557≤i) : board b w n ps i=false := by
  simp only [board]
  split
  · rw [if_neg (by omega)]
  rw [if_neg (by omega)]

theorem separate (b : Bool) (w v : Nat → Op) (n : Nat) (ps : List Part) (i : Int)
    (h : ∀k,k<n → cut 0 (k+1)≤i → i<cut 0 k → w k=v k) :
    board b w n ps i=board b v n ps i := by
  simp only [board,strip]
  split
  · split
    · split
      · rfl
      split
      · unfold data
        split
        · rw [h _ (by assumption) (by unfold cut;omega) (by unfold cut;omega)]
        rfl
      rfl
    rfl
  rfl

end Rule30.TrackSpool.Spindle.Thread
