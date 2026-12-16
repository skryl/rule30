import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectResume

/-! A finite westbound cable. At the frontier the lower
two cells are zero. The next physical Rule 30 tick therefore
copies the current bit one site west for either value. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def copy : Program := [.push 1 0,.pulse false]
def coast : Nat → Program
  | 0 => []
  | d+1 => copy ++ coast d

def tail := Ray.unit 0 false Ray.finish
def cmd (d : Nat) := coast d ++ tail
def track (x d : Nat) := result (coast d) x

theorem once (x : Nat) : Motion.legal copy x=true ∧
    (result copy x).testBit 0=x.testBit 0 := by
  have z : (prepend 1 0 x).testBit 0=false := bottom 1 0 x 0 (by decide)
  have v := congrArg (fun m => m.testBit 0) (Motion.trim 1 0 x)
  dsimp only at v
  rw [Nat.testBit_shiftRight] at v
  change (true && ((false || !(prepend 1 0 x).testBit 0) && true))=true ∧
    (Watched.tick false (prepend 1 0 x)).testBit 0=x.testBit 0
  rw [Watched.tick_zero,z,show (prepend 1 0 x).testBit 1=x.testBit 0 from v]
  simp [localRule]

theorem retain (d x : Nat) :
    Motion.legal (coast d) x=true ∧ (track x d).testBit 0=x.testBit 0 := by
  unfold track
  induction d generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨_,_,_,a,b⟩ := join copy (coast d) (fun _ => false) x
    obtain ⟨f,g⟩ := ih (result copy x)
    rw [coast,a,b,f,g,(once x).1,(once x).2]
    exact ⟨rfl,rfl⟩

theorem split (i j : Nat) : coast (i+j)=coast i ++ coast j := by
  induction i with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,coast,coast,ih,List.append_assoc]

theorem span (d : Nat) : Motion.width (coast d)=d ∧ Motion.time (coast d)=d := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [coast,(plus _ _).1,(plus _ _).2,ih.1,ih.2,
      show Motion.width copy=1 by rfl,show Motion.time copy=1 by rfl]
    omega

theorem tail_size : Motion.width tail=229 ∧ Motion.time tail=560 := by
  rw [tail,(Ray.size _ _ _).1,(Ray.size _ _ _).2.1,Ray.finish_size.1,Ray.finish_size.2]
  decide

theorem size (d : Nat) : Motion.width (cmd d)=d+229 ∧ Motion.time (cmd d)=d+560 := by
  rw [cmd,(plus _ _).1,(plus _ _).2,(span d).1,(span d).2,tail_size.1,tail_size.2]
  exact ⟨rfl,rfl⟩

theorem loaded (d x : Nat) :
    Motion.legal (cmd d) x=true ∧ Twelve.Tag (result (cmd d) x) (x.testBit 0) := by
  obtain ⟨f,g⟩ := Ray.process 0 (track x d) false Ray.finish
  have z := g.tag
  have k : Duet.first (Duet.compute Ray.finish
      (Ray.input 0 false (track x d)))=(track x d).testBit 0 := by
    have s : ∀b,Duet.first (Duet.compute Ray.finish (Ray.position b))=b := by decide
    rw [Ray.input,s,show Ray.extra 0 false=false by rfl,Bool.false_xor]
    rfl
  rw [k,(retain d x).2] at z
  obtain ⟨_,_,_,a,b⟩ := join (coast d) tail (fun _ => false) x
  rw [cmd,a,b,(retain d x).1,Bool.true_and]
  exact ⟨f,z⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
