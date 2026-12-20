import Rule30.BobbinLogicReturnCalls

/-! Either end of the queue can choose either bank and send one bit.
An untouched bank can persist through arbitrarily many calls. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open Drift (Sends)
set_option Elab.async false

structure Call where
  right : Bool
  bit : Bool
deriving DecidableEq, Repr

def path (c : Call) : Tape :=
  if c.right then signal c.bit else [0]++signal c.bit++[0]

def pad : Tape := [2,2,2,2,2]

def double (f : Bool → Tape) :=
  pad ++ (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

def before (u : Tape) := Exact.key 0 ⟨0,u⟩

def box (right : Bool) (f : Bool → Tape) :=
  if right then double f else swap (double (before ∘ f))

variable {right : Bool} {u : Tape}

theorem half (a b : Bool) (u : Tape) :
    Sends (signal b) (u.flatMap (packet a)) (signal b) (if a=b then u else []) := by
  by_cases h : a=b
  · rw [if_pos h]
    have g (i : Digit) : Sends (signal b) (packet a i) (signal b) [i] := by
      simpa [h] using packet.fires a b i
    simpa using Race.encode (u:=fun i => [i]) g u
  rw [if_neg h]
  exact Race.erased (fun i => by simpa [h] using packet.fires a b i) u

theorem double.stored (f : Bool → Tape) : Stored true (double f) :=
  ((show Stored true pad by unfold Stored;decide).append
    (Stored.build _ (packet.stored false) _)).append (Stored.build _ (packet.stored true) _)

theorem double.fires (f : Bool → Tape) (b : Bool) :
    Sends (signal b) (double f) (signal b) (f b) := by
  have d : Sends (signal b) pad (signal b) [] := by cases b <;> exact ⟨rfl,rfl⟩
  have h := ((d.join (half false b (f false))).join (half true b (f true)))
  cases b <;> simpa [double] using h

theorem box.stored (right : Bool) (f : Bool → Tape) : Stored right (box right f) := by
  cases right
  · exact (double.stored (before ∘ f)).flip
  exact double.stored f

theorem box.nonempty (right : Bool) (f : Bool → Tape) : box right f≠[] := by
  cases right <;> simp [box,swap,double,pad]

theorem box.fires (c : Call) (f : Bool → Tape) :
    Sends (path c) (box c.right f) (path c) (f c.bit) := by
  rcases c with ⟨_|_,b⟩
  · have j := (twice (double.stored (before ∘ f))).thenRun (double.fires (before ∘ f) b)
    exact j.thenRun (Sends.row (Exact.unlock 0 ⟨0,f b⟩))
  exact double.fires f b

theorem hold (c : Call) (s : Stored (!c.right) u) :
    Sends (path c) u (path c) u := by
  rcases c with ⟨_|_,b⟩
  · exact ((flip s).thenRun (fixed b s.flip)).thenRun (twice s)
  exact fixed b s

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
