import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatRun

/-! Realize the entire command stream in the initial half-row.
The two observed columns specify their western neighbor by the
Rule 30 identity. At no time is an input supplied to the run. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray Agree)

abbrev Trace := Nat → Bool × Bool

def reverse (c : Trace) (t : Nat) :=
  (localRule (c (t+1)).2 (c t).1 (c t).2,(c t).1)

def iter (c : Trace) : Nat → Trace
  | 0 => c
  | k+1 => reverse (iter c k)

def memory (q : Bool) (j : Int) := if j≤58287 then tape (ref q) j else false

def initial (c : Trace) (q : Bool) : Row := fun j =>
  if j≤58272 then (iter c (58272-j).toNat 0).2 else memory q j

theorem loadedAt (c : Trace) (q : Bool) : loaded (initial c q) q := by
  intro j l h
  rw [initial,if_neg (by omega),memory,if_pos h]

theorem blank (c : Trace) (q : Bool) (j : Int) (l : 58287<j) : initial c q j=false := by
  rw [initial,if_neg (by omega),memory,if_neg (by omega)]

theorem uniquePin (c : Trace) (j : Int) (l : j≠58287) :
    initial c false j=initial c true j := by
  simp only [initial,memory]
  split
  · rfl
  split
  · exact samePrefix true j (by omega)
  rfl

theorem source (c : Trace) (q : Bool) (t k : Nat) :
    ray (initial c q) t (58272-↑k)=(iter c k t).2 := by
  induction t generalizing k with
  | zero =>
    simp [ray,Rule30.run,initial,show (58272:Int)-↑k≤58272 by omega,
      show ((58272:Int)-(58272-↑k)).toNat=k by omega]
  | succ t ih =>
    rw [Carrier.advance,
      show (58272:Int)-↑k-2=58272-↑(k+2) by omega,
      show (58272:Int)-↑k-1=58272-↑(k+1) by omega,ih,ih,ih]
    change localRule (localRule (iter c k (t+1)).2 (iter c k t).1 (iter c k t).2)
      (iter c k t).1 (iter c k t).2=_
    exact (show ∀a b c : Bool,localRule (localRule a b c) b c=a by decide) _ _ _

theorem produced (c : Trace) (q : Bool) (t : Nat) : port (initial c q) t=c t :=
  Prod.ext (source c q t 1) (source c q t 0)

theorem always (p : Program) (q : Bool) (n : Nat) :
    Visit (initial (signal p) q) p q n :=
  visit (loadedAt _ _) (k:=n+1) (fun t _ => produced _ _ t) (Nat.lt_succ_self n)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
