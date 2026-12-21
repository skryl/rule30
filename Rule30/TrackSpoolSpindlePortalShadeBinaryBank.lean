import Rule30.TrackSpoolSpindlePortalShadeBinaryEarly
import Rule30.BobbinRelayRailTwinStageRaceGuardBranch

/-!
One finite ordinary row drives every quotient rank through a chosen
limit r. Its eastern edge carries the original independent selector.
The remaining bits are the fixed script and a common receiver.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}

def start (v : List Op) := Restart.delay v+60
def port (v : List Op) := Board.cut v+89
def size (v : List Op) (r : Nat) := port v+rank r+1
def trim (v : List Op) (a : Bool) (r : Nat) : Tape :=
  fun j=>if j<size v r then boot v a false false j else false
def board (v : List Op) (a : Bool) (r : Nat) := RingScan.row (trim v a r)
def launch (v : List Op) (a : Bool) (r : Nat) := steps (trim v a r) (start v)
def site (v : List Op) (t j : Nat) : Int := ↑(start v+t:Nat)-↑(port v+j:Nat)
def read (v : List Op) (a : Bool) (r t j : Nat) :=
  Rule30.run (board v a r) (start v+t) (site v t j)

theorem finite (v : List Op) (a : Bool) (r : Nat) (z : Int)
    (h : z≤ -↑(size v r) ∨ 0<z) : board v a r z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [trim,if_neg (by omega)]

theorem inputs (v : List Op) (a b : Bool) (r : Nat) :
    board v a r (-2)=a ∧ ∀z,z≠ -2 → board v a r z=board v b r z := by
  have p : 2<size v r := by unfold size port;omega
  refine ⟨?_,?_⟩
  · change trim v a r 2=a
    simp [trim,p,boot,Rec.concat]
  intro z l
  have e : (-z).toNat≠2 := by omega
  simp [board,RingScan.row,trim,boot,Rec.concat,e]

theorem project (v : List Op) (a : Bool) (r t j : Nat) :
    read v a r t j=steps (launch v a r) t (port v+j) := by
  rw [read,launch,←steps_add,board,←run_eq,atTime,Cascade.frame,site];congr 1;omega

theorem setup (h : Restart.Valid v₀ (0,a)) (r : Nat) :
    let x := launch v₀ a r
    let n := port v₀
    let i := Board.count v₀ a
    Future x n (signal i (phase false i)) ∧ Blank x n (rank r+1) := by
  obtain ⟨l,t,g⟩ := wired h false false
  obtain ⟨w,_⟩ := Stage.unpack g
  have p := (split (issue l w t)).2
  have q := (forward l t g).2
  have z (k : Nat) : ∀j<size v₀ r,
      steps (boot v₀ a false false) k j=steps (trim v₀ a r) k j := by
    induction k with
    | zero => exact fun j h=>(if_pos h).symm
    | succ k ih => exact Rec.pushSame ih
  have b := z (start v₀)
  rw [start,steps_add,steps_add] at b
  dsimp only [launch,start,port]
  rw [steps_add]
  refine ⟨Race.Guard.agree (by omega) p (fun j h=>b j (by unfold size port;omega)),?_⟩
  intro j h
  rw [←b _ (by unfold size port;omega)]
  exact (congrFun q j).trans (by simp [data])

theorem room (l : k≤r) : rank k≤rank r := by
  rcases Nat.eq_or_lt_of_le l with t|t
  · exact Nat.le_of_eq (congrArg rank t)
  exact Nat.le_of_lt (Dial.monotone source t)

theorem launches (h : Restart.Valid v₀ (0,a)) (l : k≤r) (b : 2^k*m≤Board.count v₀ a) :
    let z := launch v₀ a r
    Future z (port v₀+rank k) (many (wall k) m) ∧
    read v₀ a r (ticks k*m) (rank k)=odd m ∧
    ∀q<rank k,read v₀ a r (ticks k*m) q=false := by
  have g := room l
  obtain ⟨p,w⟩ := setup h r
  obtain ⟨f,_,d,e⟩ := segment (u:=mark _) (i:=Board.count v₀ a) p
    (fun q b=>w q (by omega)) b
  rw [w (rank k) (by omega),Bool.false_xor] at e
  exact ⟨f,(project ..).trans e,fun q t=>(project ..).trans (d _ t)⟩

theorem sees (h : Restart.Valid v₀ (0,a)) (u : 0<k) (l : k≤r)
    (b : 2^k*m≤Board.count v₀ a) :
    read v₀ a r (ticks k*m+offset k) (index k)=terminal k (Board.count v₀ a) m := by
  have g := room l
  obtain ⟨p,w⟩ := setup h r
  exact (project ..).trans (detects u b p (fun q l=>w q (by omega))).1

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
