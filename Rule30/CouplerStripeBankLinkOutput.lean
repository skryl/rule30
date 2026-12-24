import Rule30.CouplerStripeBankLinkPort

/-! A program launched by the comparison has a two-site output trace shared with the idle word until the exact last write. The release pin is high at that write. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

/-- The last instruction copies the running bit and sets its neighbor high. -/
def code (xs : List Bits) := xs++[Pin.one]
def waitFor (xs : List Bits) := elapsed (code xs) []
def answer (p : Bits) (xs : List Bits) (s : Bool) := (compute (Pin.step p s) xs).2

theorem finished (p : Bits) (xs : List Bits) :
    compute p (code xs)=(true,(compute p xs).2) := by
  induction xs generalizing p with
  | nil =>
    rw [code,List.nil_append,compute,compute,compute]
    simp [Pin.one,Pin.step]
  | cons q xs ih =>
    rw [code,List.cons_append,compute,compute]
    exact ih _

variable {x : Row} {u : Nat} {s : Bits} {p : Bits} {xs : List Bits}

theorem reference (h : Pulse x u s) : Ready x (idle x) (u+1) := by
  constructor
  · intro t l i g
    exact held (fun j b => h.waiting j (by omega)) _ g
  · intro i g
    exact h.others i (by omega) (by omega)

theorem launch (h : Pulse x u s) (p : Bits) (xs : List Bits)
    (g : Pin.Loaded (ray x (u+1)) (Pin.step p s.1) (code xs)) :
    Contact x (idle x) (u+1+waitFor xs) (waitFor xs) (answer p xs s.1) := by
  have f := source (reference h) g (by rw [finished])
  rw [finished] at f
  exact f

def input (p : Bits) (xs : List Bits) (d a b : Nat) :=
  setup d a b (tape p (code xs))

def time (d a b : Nat) := visit d (min a b+1)

def referenceRow (p : Bits) (xs : List Bits) := idle (tape p (code xs))

def schedule (p : Bits) (xs : List Bits) (d : Nat) :=
  Weft.Cycle (tape p (code xs)) (span (code xs)) d

theorem full (p : Bits) (xs : List Bits) : schedule p xs (span (code xs)) :=
  Weft.uniform _ (Pin.enough _)

variable {d : Nat}

theorem idleEq (p : Bits) (xs : List Bits) (d a b : Nat) :
    idle (input p xs d a b)=referenceRow p xs := by
  funext i
  rw [idle,referenceRow,idle]
  split
  · next l => exact free _ _ _ l
  rfl

theorem start (h : schedule p xs d) (a b : Nat) :
    Pin.Loaded (ray (input p xs d a b) (time d a b)) (Pin.step p (test a b)) (code xs) := by
  intro i l
  have k : range (span (code xs)) 9 := by
    have g := Pin.enough (code xs)
    unfold range
    omega
  have f : Pulse (input p xs d a b) (alarm d a b) (Duplex.order a b) := fire _ _ _ _
  rw [time,←stamp,f.write i l.2,idleEq,stamp,referenceRow,replaceAt,
    Weft.Cycle.cell h _ _ l,Weft.Cycle.cell h _ _ k]
  exact (Pin.initialLoad p (code xs)).replace (test a b) i l

theorem timing (h : schedule p xs d) (a b : Nat) :
    Contact (input p xs d a b) (referenceRow p xs) (time d a b+waitFor xs)
      (waitFor xs) (answer p xs (test a b)) := by
  have g := start h a b
  have f : Pulse (input p xs d a b) (alarm d a b) (Duplex.order a b) := fire _ _ _ _
  rw [←idleEq p xs d a b,time,←stamp]
  rw [time,←stamp] at g
  exact launch f p xs g

end Rule30.WriteChain.Bank.Link
