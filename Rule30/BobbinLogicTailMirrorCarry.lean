import Rule30.BobbinLogicTailMirrorLatchMeter

/-! A single stored high drives a carry into an unbounded unary register.
The updated low digit is itself the input to the next instruction. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
open Drift (Sends flat)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

structure Bank where
  units : Nat
  low : Bool
deriving DecidableEq, Repr

def ones (n : Nat) : Tape := List.replicate n 1
def marker (b : Bool) : Tape := if b then [0] else [2]
def Bank.data (r : Bank) := ones r.units++marker r.low
def Bank.value (r : Bank) := r.units+r.low.toNat

inductive Op
  | carry
  | grow
  | hold
  | load (b : Bool)
deriving DecidableEq, Repr

def gain : Op → Bool → Nat
  | .carry, b => 2*b.toNat
  | .grow, _ => 1
  | .hold, _ => 0
  | .load _, b => 1+b.toNat

def update : Op → Bool → Bool
  | .carry, b => !b
  | .load c, _ => c
  | _, b => b

def step (o : Op) (r : Bank) : Bank :=
  ⟨r.units+gain o r.low,update o r.low⟩

theorem successor (r : Bank) : (step .carry r).value=r.value+1 := by
  rcases r with ⟨n,b⟩
  cases b <;> simp [step,Bank.value,gain,update] <;> omega

/-- If the original population is even, a carry preserves that invariant. -/
theorem parity (n : Nat) (b : Bool) :
    step .carry ⟨2*n,b⟩=⟨2*(n+b.toNat),!b⟩ := by
  simp [step,gain,update,Nat.mul_add]

def path : Op → Tape
  | .carry => [4,2]++flat 12++[1]++flat 14++[1,4]
  | .grow => [4,4,4]
  | .hold => [0,0]
  | .load _ => [4,4,3,2,1,4,0,1,4]

def out : Op → Tape
  | .carry => [4,2]++flat 12++[1,3]++flat 13++[1,4]
  | .grow => [4,4,4]
  | .hold => [0,0]
  | .load _ => [4,4,3,2,1,0,1,1,0]

def surviving : Op → Bool → Tape
  | .load _, _ => []
  | o,b => marker (update o b)

def gift : Op → Tape
  | .load b => marker b
  | _ => []

def output (o : Op) (r : Bank) :=
  ones (r.units+gain o r.low)++surviving o r.low

theorem sameSize (o : Op) : (path o).length=(out o).length := by
  cases o <;> rfl

theorem saved (o : Op) : Sends (path o) [1] (path o) [1] := by
  apply Reel.sound
  cases o <;> decide +revert +kernel

theorem write (o : Op) (b : Bool) :
    Sends (path o) (marker b) (out o) (ones (gain o b)++surviving o b) := by
  apply Reel.sound
  cases o <;> cases b <;> decide +revert +kernel

theorem keep {p : Tape} (h : Sends p [1] p [1]) (n : Nat) :
    Sends p (ones n) p (ones n) := by
  induction n with
  | zero => exact Sends.empty _
  | succ n ih =>
    rw [ones,List.replicate_succ]
    exact h.join ih

theorem ones_add (m n : Nat) : ones (m+n)=ones m++ones n := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    rw [Nat.succ_add,ones,List.replicate_succ,←ones,ih,show ones (m+1)=1::ones m from by rw [ones,List.replicate_succ];rfl]
    rfl

theorem compute (o : Op) (r : Bank) :
    Sends (path o) r.data (out o) (output o r) := by
  simpa only [Bank.data,output,ones_add,List.append_assoc] using
    (keep (saved o) r.units).join (write o r.low)

theorem restore (o : Op) (r : Bank) : output o r++gift o=(step o r).data := by
  cases o <;> simp [Bank.data,output,step,surviving,gift,update]

theorem increment (r : Bank) :
    Sends (path .carry) r.data (out .carry) (step .carry r).data := by
  rw [←restore]
  simpa [gift] using compute .carry r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry
