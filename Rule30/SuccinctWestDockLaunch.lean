import Rule30.SuccinctWestDockRead

/-! For each distance the same western prefix works for every input.
It is computed using the trace of one fixed reference block. The raw
block and the periodic eastern half alone determine this trace. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 2500000
attribute [local irreducible] Rule30.run

def date (k : Nat) := 68608*k+1444
def left (k : Nat) : Int := -↑(date k)
def raw (k : Nat) (u v : Bool) : Row := fun i =>
  if i<left k+20 then (seed u v).testBit (i-left k).toNat else pattern 4 1427 i

def trace (k t : Nat) := word (run (raw k true true) t) (left k+↑t) 2
def pad (k : Nat) := HiddenTile.Restart.under (trace k) 0 (date k) stripe
def board (k : Nat) (u v : Bool) : Row := fun i =>
  if i<left k then pad k i else raw k u v i

theorem west (k : Nat) (u v : Bool) (i : Int) (l : i< -4*↑(date k)) :
    board k u v i=stripe i := by
  rw [board,if_pos (show i<left k by unfold left;omega)]
  exact HiddenTile.Restart.Past.underneath (y:=stripe) (b:=0) (j:=0) (fun _ _ => rfl)
    (by decide) (trace k) (date k) i (by omega)

theorem east (k : Nat) (u v : Bool) (i : Int) (l : left k+20≤i) :
    board k u v i=pattern 4 1427 i := by
  rw [board,if_neg (by omega),raw,if_neg (by omega)]

theorem start (k : Nat) (u v : Bool) : View (board k u v) (left k) (seed u v) := by
  constructor
  · intro i l
    rw [board,if_neg (by omega),raw,if_pos (by omega),
      show (left k+↑i-left k).toNat=i by omega]
  intro i
  rw [east _ _ _ _ (by omega),Packet.supply,pattern,pattern]
  change Barrier.blue.testBit (((1427+(left k+20+↑i))%67).toNat)=
    Barrier.blue.testBit ((((3:Int)+↑i)%67).toNat)
  congr 2
  unfold left date
  omega

theorem literals (k : Nat) (u v : Bool) (i : Int) :
    board k u v i=
      if i=left k+15 ∨ i=left k+18 then u
      else if i=left k+16 then v else board k false false i := by
  by_cases a : i<left k
  · rw [board,board,if_pos a,if_pos a,if_neg (by omega),if_neg (by omega)]
  by_cases b : left k+20≤i
  · rw [east _ _ _ _ b,east _ _ _ _ b,if_neg (by omega),if_neg (by omega)]
  let j : Fin 20 := ⟨(i-left k).toNat,by omega⟩
  have h (r s : Bool) := (start k r s).1 j.val j.isLt
  have q : left k+↑j.val=i := by unfold j;dsimp;omega
  have w (r s : Bool) := (h r s).trans (pins r s j)
  rw [←q,w,w]
  repeat' first | rfl | omega | split

theorem lock (k : Nat) : ∀i : Int,i<0 → run (board k true true) (date k) i=stripe i := by
  have a : ∀i : Int,i<0-↑(date k) →
      run (board k true true) 0 i=HiddenTile.Restart.under (trace k) 0 (date k) stripe i := by
    intro i l
    rw [Rule30.run,board,if_pos (by unfold left;omega)]
    rfl
  have b : ∀r : Nat,r<date k →
      HiddenTile.Strip (Ruler.frame (board k true true) (0+r))
        (0-↑(date k)-↑(0:Nat)) 2 (trace k r) := by
    intro r _ i l
    rw [Ruler.frame,trace,takeWord _ _ _ _ l,Nat.zero_add,
      show 0-↑(date k)-↑(0:Nat)+↑i+↑r=left k+↑r+↑i by unfold left;omega]
    apply light_cone
    intro j h _
    exact if_neg (by omega)
  simpa only [Nat.zero_add] using HiddenTile.Restart.realized a b

end Rule30.Succinct.West.Wave.Dock
