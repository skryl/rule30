import Rule30.SuccinctWestCubeCounterRead

/-! One reference evolution supplies a common finite western prefix.
It is independent of both command bits and both register bits.
It fixes the rejected increment of three on an alternating stripe.
No condition is imposed on the half-line east of the seven-site band
at the time the stripe forms. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 1000
attribute [local irreducible] Rule30.run

def date (k : Nat) := 548864*k+30993
def left (k : Nat) : Int := -↑(date k)
def trace (k t : Nat) := word (run (raw (left k) true false 3) t) (left k-6+↑t) 2
def pad (k : Nat) := HiddenTile.Restart.under (trace k) (-6) (date k) Dock.stripe

def board (k : Nat) (up q : Bool) (b : Fin 4) : Row := fun i =>
  if i<left k-6 then pad k i else raw (left k) up q b i

theorem west (k : Nat) (up q : Bool) (b : Fin 4) (i : Int) (l : i< -6-4*↑(date k)) :
    board k up q b i=Dock.stripe i := by
  rw [board,if_pos (show i<left k-6 by unfold left;omega)]
  exact HiddenTile.Restart.Past.underneath (y:=Dock.stripe) (b:= -6) (j:= -6)
    (fun _ _ => rfl) (by decide) (trace k) (date k) i (by omega)

theorem east (k : Nat) (up q : Bool) (b : Fin 4) (i : Int) (l : left k+23≤i) :
    board k up q b i=pattern 4 30998 i := by
  rw [board,if_neg (by omega),raw,if_neg (by omega),if_neg (by omega),pattern,pattern]
  change Barrier.blue.testBit (((5-left k+i)%67).toNat)=
    Barrier.blue.testBit (((30998+i)%67).toNat)
  rw [show (5-left k+i)%67=(30998+i)%67 by unfold left date;omega]

theorem start (k : Nat) (up q : Bool) (b : Fin 4) :
    Register (board k up q b) (left k) up q b :=
  same (launch _ _ _ _) fun _ l => if_neg (by omega)

theorem literals (k : Nat) (up q : Bool) (b : Fin 4) (i : Int) :
    board k up q b i=
      if i=left k then !q
      else if left k-4≤i ∧ i≤left k-2 then up
      else if i=left k-5 then b.val.testBit 0
      else if i=left k-6 then b.val.testBit 1
      else board k false false 0 i := by
  by_cases a : i<left k-6
  · rw [board,board,if_pos a,if_pos a,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
  by_cases c : left k<i
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      board,board,if_neg (by omega),if_neg (by omega)]
    have z := outside (launch (left k) up q b) (launch (left k) up false b) i c
    rw [z,raw,raw,if_neg (show ¬i<left k by omega),if_neg (show ¬i<left k by omega)]
  by_cases e : i=left k
  · rw [if_pos e,e,board,if_neg (by omega),raw,if_neg (by omega),if_pos (by omega),
      Int.sub_self,Int.toNat_zero]
    cases q <;> decide
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := digits (start k up q b)
  have v := (digits (start k false false 0)).1
  have u : i=left k-1 ∨ i=left k-2 ∨ i=left k-3 ∨ i=left k-4 ∨ i=left k-5 ∨ i=left k-6 :=
    by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),d1,v]
  · rw [if_neg (by omega),if_pos (by omega),d2]
  · rw [if_neg (by omega),if_pos (by omega),d3]
  · rw [if_neg (by omega),if_pos (by omega),d4]
  · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),d5]
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),d6]

theorem lock (k : Nat) :
    ∀i : Int,i< -6 → run (board k true false 3) (date k) i=Dock.stripe i := by
  have a : ∀i : Int,i< -6-↑(date k) →
      run (board k true false 3) 0 i=
        HiddenTile.Restart.under (trace k) (-6) (date k) Dock.stripe i := by
    intro i l
    rw [Rule30.run,board,if_pos (by unfold left;omega)]
    rfl
  have b : ∀r : Nat,r<date k →
      HiddenTile.Strip (Ruler.frame (board k true false 3) (0+r))
        (-6-↑(date k)-↑(0:Nat)) 2 (trace k r) := by
    intro r _ i l
    rw [Ruler.frame,trace,takeWord _ _ _ _ l,Nat.zero_add,
      show -6-↑(date k)-↑(0:Nat)+↑i+↑r=left k-6+↑r+↑i by unfold left;omega]
    apply light_cone
    intro j h _
    exact if_neg (by omega)
  simpa only [Nat.zero_add] using HiddenTile.Restart.realized a b

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Receiver
