import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveTarget

/-! Track the leading effect of a complement pulse on the
outgoing active address. The two parities matter. One arrival
flips the phase bit and the other overwrites it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray)

def edge (t : Nat) : Int := 58271+2*↑t

def wait (q : Bool) := if q then 85533 else 14797

variable {x : Row} {q : Bool}

theorem portNow (h : present x true) :
    x 58271=(!tape low 58271) ∧ x 58272=tape low 58272 := by
  have g := h 0 (by rw [duration];decide)
  rw [shape,if_pos (by decide),port,port,Prod.mk.injEq] at g
  exact ⟨g.1.trans firstToggle,g.2.trans (plain true false 58272 (by decide) (by decide))⟩

theorem outside (s : staged x q) (h : present x true) (t : Nat) (i : Int)
    (l : edge t<i) (a : i<dest q) : ray x t i=ray (tape (ref q)) t i := by
  induction t generalizing i with
  | zero =>
    unfold edge at l
    by_cases e : i=58272
    · subst i
      exact (portNow h).2.trans (samePrefix q _ (by decide))
    simpa [ray,Rule30.run] using s i (by omega) (by omega)
  | succ t ih =>
    unfold edge at *
    rw [Carrier.advance,Carrier.advance,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

theorem front (s : staged x q) (h : present x true) (t : Nat) (l : edge t<dest q) :
    ray x t (edge t)=(!ray (tape (ref q)) t (edge t)) := by
  induction t with
  | zero =>
    exact (portNow h).1.trans (congrArg Bool.not (samePrefix q _ (by decide)))
  | succ t ih =>
    have g : edge (t+1)=edge t+2 := by unfold edge;omega
    rw [Carrier.advance,Carrier.advance,show edge (t+1)-2=edge t by omega,
      ih (by omega),outside s h _ (edge (t+1)-1) (by omega) (by omega),
      outside s h _ (edge (t+1)) (by omega) l]
    exact (show ∀a b c : Bool,localRule (!a) b c=(!localRule a b c) by decide) _ _ _

theorem shield (q : Bool) (t : Nat) (l : t<wait q) : edge t<↑(dest q)-2 := by
  cases q <;> simp [wait,dest,edge] at * <;> omega

theorem beforeArrival (s : staged x q) (h : present x true) (t : Nat) (l : t≤wait q) :
    ray x t (dest q)=value q (x (dest q)) t := by
  induction t with
  | zero =>
    change x (dest q)=(phase q 0 ^^ (phase q 0 ^^ x (dest q)))
    exact (show ∀u v : Bool,v=(u ^^ (u ^^ v)) by decide) _ _
  | succ t ih =>
    have w := shield q t l
    unfold value phase at *
    rw [Carrier.advance x t,Carrier.advance (tape (ref q)) t,
      outside s h _ (↑(dest q)-2) w (by omega),
      outside s h _ (↑(dest q)-1) (by omega) (by omega),guard,
      ih (by omega),localRule,localRule,Bool.false_or,Bool.false_or,Bool.xor_assoc]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
