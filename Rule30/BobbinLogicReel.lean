import Rule30.ForwardLoomBobbinDriftResult

/-! Regenerating unary counters on the original five-rule FIFO.
The two arms of a reel advance both counts while jointly restoring all six
boundary phases. A bank can therefore share a single timing word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

/-- The six write phases seen by the left and right counter respectively. -/
def path : Tape := [4,0,1,4,1,4]
def other : Tape := [4,1,4,4,0,1]

def west : Tape := [0,2,3,0,2,1,1,3,2,3,4,0,2,4,0,3,4,0,2,4,0,4,4,1,0,1,0,1,3,4,3,0,1,1,2,1,2,4,1,2,4,1,2,0,0,2,3,3,4,3,2,3,2,1,3,2,3,3,4,1,0,4,0,1,2,1,2,3,2,3,4,3,3,1,2,1,2,3,0,2,3,1,3,1,3,2,3,3,4,3,1,2,3,0,1,1,2,2,1,1,2,4,0,4,0,4,0,4,0,1,4,0,1,2,3,2,3,2,0,0,3,4,0,1,3,0,4,0,1,0,4,4,4,1,0,2,3,1,2,1,2,1]
def east : Tape := [3,4,4,4,3,3,0,1,2,1,0,1,2,3,0,1,2,3,1,2,0,1,3,4,0,3,0,0,4,0,4,0,4,0,2,3,1,1,2,3,2,3,0,1,2,3,0,1,2,3,2,3,2,3,0,1,2,3,0,3,4,1,2,4,0,2,2,4,4,3,4,2,4,3,3,3,4,0,4,0,4,0,2,3,3,4,0,2,4,0,2,4,0,4,0,3,3,4,0,4,0,3,4,0,0,1,3,0,1,1,2,4,1,2,2,3,0,2,3,3,4,1,3,4,3,4,4,0,2,4,0,3,4,0,0,1,0,1,0,1,3,4,1,2,4,0,2,3,0,1,0,1,0,1,0,3,4,4,0]

/-- One executable test of both phase control and the entire descendant word. -/
def check : Tape → Tape → Tape → Tape → Bool
  | [],u,[],v => u == v
  | p::s,u,q::t,v =>
    let w := Exact.sendFast p u
    w.write == q && check s w.ones t v
  | _,_,_,_ => false

theorem sound {s u t v : Tape} (h : check s u t v = true) : Sends s u t v := by
  induction s generalizing u t with
  | nil =>
    cases t with
    | nil => exact ⟨rfl, by simpa [check] using h⟩
    | cons => contradiction
  | cons p s ih =>
    cases t with
    | nil => contradiction
    | cons q t =>
      rw [check,Exact.sendFast.eq,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨a,b⟩ := ih h.2
      rw [Sends,act,below,h.1,a,b]
      exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2000000 in
theorem forward : Sends path west other ([1,1,1] ++ west) := by
  apply sound
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem back : Sends other east path ([2,2,2] ++ east) := by
  apply sound
  decide +kernel

def ticks (x : Digit) (n : Nat) := rep [x] n
def pair (m n : Nat) := ticks 1 m ++ west ++ ticks 2 n ++ east

theorem ticks_add (x : Digit) (m n : Nat) :
    ticks x (m+n) = ticks x m ++ ticks x n := Action.rep.add [x] m n

theorem ticks_size (x : Digit) (m : Nat) : (ticks x m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ticks,rep,←ticks,List.length_append,ih,Nat.add_comm]; rfl

theorem pair_size (m n : Nat) : (pair m n).length = m+n+301 := by
  rw [pair,List.length_append,List.length_append,List.length_append,ticks_size,ticks_size,
    show west.length = 142 by rfl,show east.length = 159 by rfl]
  omega

theorem copies {x y : Digit} {s : Tape} (h : Sends s [x] s [y]) (m : Nat) :
    Sends s (ticks x m) s (ticks y m) := Scale.copies h m

theorem wind (m n : Nat) : Sends path (pair m n) path (pair (m+3) (n+3)) := by
  have a : Sends path [1] path [1] := by apply sound; decide +kernel
  have b : Sends other [2] other [2] := by apply sound; decide +kernel
  have h := (((copies a m).join forward).join (copies b n)).join back
  rw [pair,pair,ticks_add,ticks_add 2]
  simp only [List.append_assoc]
  simpa only [pair,List.append_assoc,show ticks 1 3 = [1,1,1] by rfl,
    show ticks 2 3 = [2,2,2] by rfl] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
