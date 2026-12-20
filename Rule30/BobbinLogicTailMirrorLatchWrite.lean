import Rule30.BobbinLogicTailMirrorLatch

/-! A pair of complementary one-high signals encloses a conditional
writer. Each selected letter restores the same five phase positions.
The writer can therefore return an arbitrary successor tape and
duplicate the live value any number of times on that tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def lane (b : Bool) : Tape := [if b then 1 else 0,0,2,2,0]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [0,0,0,0,3,1,2,2,2,3,3,1,3,3,1,1,2,2,2,2,1,0,2,2,2,1,2,2,2,1,1,1,1,2,2,2,2,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,0,3,3,0,3,3,4]
  | false, ⟨1,_⟩ => [3,1,2,2,2,3,3,1,3,3,1,2,2,2,2,0,1,1,0,2,2,2,1,2,2,2,1,1,1,1,2,2,2,2,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,3,3,3,1,1,1,4,0,3,3,4]
  | false, ⟨2,_⟩ => [3,1,0,0,0,3,3,3,4,2,2,2,2,4,3,1,1,1,0,1,2,2,0,0,0,0,2,2,0,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,0,0,3,3,0,3,3,4]
  | false, ⟨3,_⟩ => [3,3,1,2,3,3,4,3,1,1,0,1,2,2,2,1,1,1,2,2,2,1,1,1,1,2,0,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,3,3,0,3,3,4]
  | false, _ => [3,3,1,2,3,3,4,3,1,1,1,0,2,2,2,1,1,1,2,2,2,1,1,2,2,1,2,2,2,2,1,1,2,1,1,1,1,2,2,0,0,0,0,2,2,0,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,0,3,3,0,3,3,4]
  | true, ⟨0,_⟩ => [3,1,0,0,0,0,2,2,3,3,1,3,1,1,4,3,1,1,2,2,2,1,1,1,1,2,2,2,2,1,1,0,2,2,0,0,2,1,2,2,2,1,1,1,1,2,2,2,2,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,3,3,3,1,1,1,1,0,3,3,4]
  | true, ⟨1,_⟩ => [0,0,3,1,2,0,3,3,3,2,2,2,2,4,1,1,4,3,1,1,1,2,2,2,0,0,2,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,3,3,3,1,1,1,4,0,3,3,4]
  | true, ⟨2,_⟩ => [3,1,2,2,2,2,0,0,0,2,2,1,3,3,3,3,0,0,1,1,0,4,3,3,3,1,1,1,1,0,3,3,4]
  | true, ⟨3,_⟩ => [3,1,0,0,0,0,2,3,3,4,3,1,4,1,1,1,1,2,1,1,1,4,3,1,1,1,2,2,2,2,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,3,3,0,3,3,4]
  | true, _ => [3,1,0,0,0,3,3,3,4,2,2,2,2,4,1,1,1,2,1,4,3,1,1,1,2,2,0,0,0,0,2,2,0,1,2,4,0,0,0,1,1,1,0,0,0,1,1,0,4,0,0,0,0,3,0,0,0,0,3,3,0,3,3,4]

theorem letter (a b : Bool) (d : Digit) :
    Sends (lane b) (packet a d) (lane b) (if a=b then [d] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem half (a b : Bool) (u : Tape) :
    Sends (lane b) (u.flatMap (packet a)) (lane b) (if a=b then u else []) := by
  induction u with
  | nil => simp only [List.flatMap_nil,ite_self];exact Sends.empty _
  | cons d u ih =>
    have g := (letter a b d).join ih
    rw [List.flatMap_cons]
    by_cases e : a=b <;> simpa [e] using g

def write (f : Bool → Tape) :=
  (f false).flatMap (packet false)++(f true).flatMap (packet true)

theorem choose (b : Bool) (f : Bool → Tape) :
    Sends (lane b) (write f) (lane b) (f b) := by
  have k := (half false b (f false)).join (half true b (f true))
  cases b <;> simpa [write] using k

theorem enter (b : Bool) : Sends (lane false) (rail b) (lane b) [] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem exit (b : Bool) : Sends (lane b) (rail (!b)) (lane true) [] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem paired (b : Bool) (f : Bool → Tape) :
    Sends (lane false) (rail b++write f++rail (!b)) (lane true) (f b) := by
  simpa using ((enter b).join (choose b f)).join (exit b)

theorem copy (b : Bool) (n : Nat) :
    Sends (lane false)
      (rail b++write (fun d => Action.rep (cell d) n)++rail (!b))
      (lane true) (Action.rep (cell b) n) := paired _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch
