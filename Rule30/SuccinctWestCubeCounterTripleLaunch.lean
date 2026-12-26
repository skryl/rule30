import Rule30.SuccinctWestCubeCounterTripleRead

/-! A common guard for the sign, enable and target inputs. The
reference launch is the high product with a low target. The target and enable each
occur at one site. The sign uses three adjacent sites. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 4600000
attribute [local irreducible] Rule30.run

def date (k : Nat) := 140509184*k+90956
def left (k : Nat) : Int := -↑(date k)-1
def base (k : Nat) (up q c : Bool) : Row := fun i =>
  if i<left k+35 then (seed up q c).testBit (i-left k).toNat else pattern 4 90950 i

def trace (k t : Nat) := word (run (base k true true false) t) (left k+↑t) 2
def pad (k : Nat) := HiddenTile.Restart.under (trace k) (-1) (date k) Dock.stripe

def board (k : Nat) (up q c : Bool) : Row := fun i =>
  if i<left k then pad k i else base k up q c i

theorem west (k : Nat) (up q c : Bool) (i : Int) (l : i< -1-4*↑(date k)) :
    board k up q c i=Dock.stripe i := by
  rw [board,if_pos (show i<left k by unfold left;omega)]
  exact HiddenTile.Restart.Past.underneath (y:=Dock.stripe) (b:= -1) (j:= -1)
    (fun _ _ => rfl) (by decide) (trace k) (date k) i (by omega)

theorem east (k : Nat) (up q c : Bool) (i : Int) (l : left k+35≤i) :
    board k up q c i=pattern 4 90950 i := by
  rw [board,if_neg (by omega),base,if_neg (by omega)]

theorem start (k : Nat) (up q c : Bool) : Ready (board k up q c) (left k) up q c := by
  constructor
  · intro i l
    rw [board,if_neg (by omega),base,if_pos (by omega),show (left k+↑i-left k).toNat=i by omega]
  intro i
  rw [east _ _ _ _ _ (by omega),Transport.supply,pattern,pattern]
  change Barrier.blue.testBit (((90950+(left k+35+↑i))%67).toNat)=
    Barrier.blue.testBit ((((3:Int)+↑(25:Nat)+↑i)%67).toNat)
  rw [show (90950+(left k+35+↑i))%67=(3+↑(25:Nat)+↑i)%67 by unfold left date;omega]

theorem literals (k : Nat) (up q c : Bool) (i : Int) :
    board k up q c i=
      if i=left k then c
      else if left k+8≤i ∧ i≤left k+10 then up
      else if i=left k+12 then !q
      else board k false false false i := by
  by_cases a : i<left k
  · rw [board,board,if_pos a,if_pos a,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases b : left k+35≤i
  · rw [east _ _ _ _ _ b,east _ _ _ _ _ b,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  let j : Fin 35 := ⟨(i-left k).toNat,by omega⟩
  have g : ∀up q c,∀j : Fin 35,(seed up q c).testBit j.val=
      if j.val=0 then c else if 8≤j.val ∧ j.val≤10 then up
      else if j.val=12 then !q else (seed false false false).testBit j.val := by decide +kernel
  have e : left k+↑j.val=i := by unfold j;dsimp;omega
  rw [←e,(start k up q c).1 j.val j.isLt,(start k false false false).1 j.val j.isLt,g up q c j]
  repeat' first | rfl | omega | split

theorem lock (k : Nat) :
    ∀i : Int,i< -1 → run (board k true true false) (date k) i=Dock.stripe i := by
  have a : ∀i : Int,i< -1-↑(date k) →
      run (board k true true false) 0 i=
        HiddenTile.Restart.under (trace k) (-1) (date k) Dock.stripe i := by
    intro i l
    rw [Rule30.run,board,if_pos (by unfold left;omega)]
    rfl
  have b : ∀r : Nat,r<date k →
      HiddenTile.Strip (Ruler.frame (board k true true false) (0+r))
        (-1-↑(date k)-↑(0:Nat)) 2 (trace k r) := by
    intro r _ i l
    rw [Ruler.frame,trace,takeWord _ _ _ _ l,Nat.zero_add,
      show -1-↑(date k)-↑(0:Nat)+↑i+↑r=left k+↑r+↑i by unfold left;omega]
    apply light_cone
    intro j h _
    exact if_neg (by omega)
  simpa only [Nat.zero_add] using HiddenTile.Restart.realized a b

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
