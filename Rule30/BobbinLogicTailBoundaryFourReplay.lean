import Rule30.BobbinLogicTailBoundaryFourWire
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaBoard

/-! A finite physical replay of supplied commands. The initial board is
compiled from the head stream of the augmented source. It therefore
depends on the execution. The probe observations alone do not implement
the FIFO gate or give a fixed all-time Rule 30 alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
set_option Elab.async false
set_option maxHeartbeats 2200000

def records (x : Cell) : Nat → List Dfa.Map
  | 0 => []
  | n+1 => key (pins x)::records (next x) n

theorem records.length (x : Cell) (n : Nat) : (records x n).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [records,List.length_cons,ih]

theorem records.split (x : Cell) (m n : Nat) :
    records x (m+n)=records x m++records (run x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,records,records,run,List.cons_append,ih]

theorem records.mode (x : Cell) (n : Nat) :
    Dfa.result (records x n) x.1.mode=(run x n).1.mode := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [records,Dfa.result,(update x).1,ih];rfl

def board (x : Cut) (n : Nat) := Dfa.board (records (enter x) n)
def sample (x : Cut) (n j : Nat) :=
  Rule30.run (RingScan.row (board x n)) (15+1002*j) (-11-501*(j:Int))

theorem finite (x : Cut) (n : Nat) : drop (board x n) (30+1503*n)=Dfa.blank := by
  have h := Dfa.finite (records (enter x) n)
  rw [Dfa.extent,records.length] at h
  exact h

theorem observed (x : Cut) (n j : Nat) (l : j≤n) :
    sample x n j=decide ((run (enter x) j).1.mode.val=0) ∧
    report (pins (run (enter x) j)) (sample x n j)=read (run (enter x) j) := by
  have h := Dfa.raw (records (enter x) j) (records (run (enter x) j) (n-j))
  rw [←records.split,Nat.add_sub_of_le l,records.length,
    show (0 : Mode)=(enter x).1.mode from rfl,records.mode] at h
  change sample x n j=_ at h
  exact ⟨h,by rw [h];exact (update _).2.2⟩

theorem replay (k m : Nat) (r : m%5≠0) :
    let x := init (5^k*m)
    let t := instant x k
    ∀j,j≤t → (report (pins (run (enter x) j)) (sample x t j)=true ↔ j=t) := by
  dsimp only
  intro j l
  rw [(observed _ _ _ l).2]
  obtain ⟨a,b,_⟩ := firstHit k m r
  rcases Nat.eq_or_lt_of_le l with e|g
  · rw [e]
    exact iff_of_true b rfl
  · rw [a _ g]
    simp [Nat.ne_of_lt g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
