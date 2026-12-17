import Rule30.GridLogicTwoStep

/-!
Verify both two-tick links across an entire program library.
At ticks 49 and 51, sites 2 and 3 have no dependence on the
first fresh digit at site -50. This gives a uniform finite check.
-/
namespace Rule30.Grid.Logic
open Wire (Digits)
open Plan.Packed (ones ones_bit)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def ActiveCheck (p : Library) (s : Input) : Prop :=
  let x := result p s 40 49 4
  let y := result p s 40 51 2
  slice x 1=target s ∧ (slice x 2 ||| slice x 3)=ones lanes ∧
    (slice y 0 ||| slice y 1)=ones lanes

theorem verified {p : Library} (h : ∀ s,ActiveCheck p s)
    (k : Key) (s : Input) (w : Digits) :
    let x := board p 40 k s w
    run x 49 1=value k s ∧ awake (run x 49)=true ∧ awake (run x 51)=true := by
  have g := h s
  unfold ActiveCheck at g
  dsimp only at g
  obtain ⟨a,b,c⟩ := g
  have f := high_bit _ _ k s w 49 4 1 (by decide) a
  rw [show -(↑(40:Nat):Int)-9+↑(49:Nat)+↑(1:Nat)=1 by decide] at f
  let take := fun i : Nat => i.testBit k.val
  have u := congrArg take b
  have v := congrArg take c
  dsimp only [take] at u v
  rw [Nat.testBit_or,ones_bit,decide_eq_true (show k.val<lanes from k.isLt),
    slice_bit _ _ _ _ w _ _ _ (by decide),slice_bit _ _ _ _ w _ _ _ (by decide),
    show -(↑(40:Nat):Int)-9+↑(49:Nat)+↑(2:Nat)=2 by decide,
    show -(↑(40:Nat):Int)-9+↑(49:Nat)+↑(3:Nat)=3 by decide] at u
  rw [Nat.testBit_or,ones_bit,decide_eq_true (show k.val<lanes from k.isLt),
    slice_bit _ _ _ _ w _ _ _ (by decide),slice_bit _ _ _ _ w _ _ _ (by decide),
    show -(↑(40:Nat):Int)-9+↑(51:Nat)+↑(0:Nat)=2 by decide,
    show -(↑(40:Nat):Int)-9+↑(51:Nat)+↑(1:Nat)=3 by decide] at v
  exact ⟨f,u,v⟩

theorem successive {p : Library} (h : ∀ s,ActiveCheck p s)
    (k : Key) (s : Input) (w : Digits) :
    let x := board p 40 k s w
    let y := run x 49
    let z := run x 51
    y 1=value k s ∧ twoLink y ∧ z 1=(y 1 ^^ source y) ∧
      twoLink z ∧ run x 53 1=(z 1 ^^ source z) := by
  obtain ⟨f,a,b⟩ := verified h k s w
  obtain ⟨u,v⟩ := carry_two _ a
  obtain ⟨r,t⟩ := carry_two _ b
  exact ⟨f,v,u,t,r⟩

theorem operation (p : Library) (k : Key) (s : Input) :
    ∃ a : Product.Mask, ∀ w : Digits,
      let x := board p 40 k s w
      run x 53 1=Product.applyGate a (run x 51 1) (w 1) (w 2) := by
  let z : Digits := fun _ => false
  obtain ⟨a,g⟩ := Product.overlap 0 (packet s) (tape p 40 k s z) 21
  refine ⟨a,fun w => ?_⟩
  have d : ∀ j,j+1<2*21 → tape p 40 k s w j=tape p 40 k s z j := by
    intro j l
    simp only [tape,if_pos (show j≤40 by omega)]
  have e := g (tape p 40 k s w) d
  rw [show tape p 40 k s w (2*21)=w 1 by simp [tape],
    show tape p 40 k s w (2*21+1)=w 2 by simp [tape]] at e
  exact e

theorem at_entry (p : Library) (k : Key) (s : Input) (w : Digits) (i : Nat) :
    let x := board p 40 k s w
    let v := board p 40 k s (Wire.Head.flip w i)
    Rightmost (run x 49) (run v 49) (-1-↑i) := by
  have d := Wire.Head.flipped (tape p 40 k s w) (40+1+i)
  have a := Product.enters 0 (packet s) (t:=40) (k:=1+i)
    (by rw [← Nat.add_assoc];exact d :
      Wire.Head.differs (tape p 40 k s w) (Wire.Head.flip (tape p 40 k s w) (40+1+i))
        (40+(1+i)))
  rw [show -↑(1+i:Nat)=(-1-↑i:Int) by omega,←fresh] at a
  exact a

theorem supplies (p : Library) (k : Key) (s : Input) (w : Digits) :
    let x := board p 40 k s w
    let y := board p 40 k s (Wire.Head.flip w 0)
    let z := board p 40 k s (Wire.Head.flip w 2)
    (run x 49 1=run y 49 1 ∧ awake (run x 49)=awake (run y 49) ∧
      source (run x 49)≠source (run y 49) ∧ run x 51 1≠run y 51 1) ∧
    (run x 51 1=run z 51 1 ∧ awake (run x 51)=awake (run z 51) ∧
      source (run x 51)≠source (run z 51) ∧ run x 53 1≠run z 53 1) :=
  ⟨two_controls (at_entry p k s w 0),two_controls ((at_entry p k s w 2).after 2)⟩

theorem limit (p : Library) (k : Key) (s : Input) (w : Digits) :
    let a := Wire.Head.flip w 0
    let b := Wire.Head.flip w 1
    let c := Wire.Head.flip a 1
    let valid := fun t => twoLink (run (board p 40 k s t) 53)
    ¬(valid w ∧ valid a ∧ valid b ∧ valid c) :=
  third_stop (at_entry p k s w 0) (at_entry p k s w 1)
    (at_entry p k s (Wire.Head.flip w 0) 1)

end Rule30.Grid.Logic
