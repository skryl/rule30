import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandRetain

/-!
An isolated computed first bit and a distant eastern operand physically meet in a half adder.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def operand (v : Bool) : Nat := if v then 2^1024 else 0

def first (u : Bool) : Op := ⟨2,u⟩

def finalOp (z : Bool) : Op := ⟨4,z⟩

def train (u : Bool) := first u :: List.replicate 712 (first false) ++ [first true]

def program (u z : Bool) := train u ++ [finalOp z]

def initial (u v z : Bool) := launchWord (program u z) (operand v)

def beforeGate (u v z : Bool) := Rule30.run (initial u v z) 5712

def literal (u v : Bool) : Nat :=
  if u then (if v then 22930 else 38081) else (if v then 55142 else 950)

theorem trainCount (u : Bool) : (train u).length=714 := by simp [train]

theorem programCount (u z : Bool) : (program u z).length=715 := by
  rw [program,List.length_append,trainCount]
  rfl

def walk (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => transfer (first false) (walk w n)

theorem commute (n w : Nat) :
    walk (transfer (first false) w) n=transfer (first false) (walk w n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,walk]

theorem fold (n w : Nat) :
    compute (List.replicate n (first false) ++ [first true]) w=
      transfer (first true) (walk w n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,compute,ih,commute,walk]

theorem table (u v : Bool) : compute (train u) (operand v)%65536=literal u v := by
  change compute (first u::(List.replicate 712 (first false) ++ [first true])) _%_ = _
  rw [compute,fold]
  cases u <;> cases v <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Return
