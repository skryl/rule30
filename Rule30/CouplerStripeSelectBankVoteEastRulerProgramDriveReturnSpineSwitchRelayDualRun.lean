import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualCode

/-! Interpret both raw dispatches as genuine launches.
Their first durations are both three ticks. The second
durations are determined by the current guard values
and range from two to four ticks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {t q : Nat} {u v : Table} {s : Bool}

structure Visit (x : Row) (t : Nat) (u v : Table) (s : Bool) : Prop where
  source : output x 0 (-38) t 0=s
  first : entry x 0 (-38) t 0=u
  second : entry x 0 (-38) t 1=v
  stamp : date x 0 (-38) t 1=t+3
  late : t+5≤date x 0 (-38) t 2
  early : date x 0 (-38) t 2≤t+7
  read : output x 0 (-38) t 1=applyBit u s
  done : output x 0 (-38) t 2=applyBit v (applyBit u s)

theorem firstLow (h : Suffix x t (-44) q) (c : Ready q u v s) :
    Flow.First x (-38) t 1 := by
  constructor
  · intro n l
    rw [show n=0 by omega,Nat.add_zero,←same]
    exact (h 7).trans c.2.1
  rw [←same]
  exact (h.after 1 7).trans c.2.2.1

theorem secondLow (h : Suffix x t (-44) q)
    (c : (walk q (delay q)).testBit 4=false) :
    Flow.First x (-41) t (delay q) := by
  constructor
  · intro n l
    unfold delay at l
    by_cases g : q.testBit 4=true
    · rw [if_pos g] at l
      by_cases s : (hop q).testBit 4=true
      · rw [if_pos s] at l
        rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
        · rw [Nat.add_zero,←same];exact (h 4).trans g
        rw [←same];exact (h.after 1 4).trans s
      rw [if_neg s] at l
      rw [show n=0 by omega,Nat.add_zero,←same];exact (h 4).trans g
    rw [if_neg g] at l
    omega
  rw [←same]
  exact (h.after (delay q) 4).trans c

private theorem tripleEq (f : Bool → Bool → Bool → Table) {a b c d e g : Bool}
    (ha : a=d) (hb : b=e) (hc : c=g) : f a b c=f d e g := by rw [ha,hb,hc]

theorem actual (h : Suffix x t (-44) q) (c : Ready q u v s) (b : Flow.Beacon x 0) :
    Visit x t u v s := by
  have g : site (-38) 0= -38 := by decide
  have z : site (-38) 1= -41 := by decide
  have w : wait x 0 (-38) t 0=1 := by
    rw [wait,g,date]
    exact Flow.same (Flow.due b (by decide) _) (firstLow h c)
  have a : output x 0 (-38) t 0=s := by
    rw [output,state,port,g,date,←same]
    exact (h 6).trans c.1
  have e : entry x 0 (-38) t 0=u := by
    dsimp only [entry]
    rw [w,state,port,g,date,←same,←same,←same,←same]
    exact (tripleEq (decode 1) (h 5) (h 4) (h 3)).trans c.2.2.2.1
  have d : date x 0 (-38) t 1=t+3 := by rw [dateNext,date,w]
  have y := h.after 3
  have f : wait x 0 (-38) t 1=delay (walk q 3) := by
    rw [wait,z,d]
    exact Flow.same (Flow.due b (by decide) _) (secondLow y c.2.2.2.2.1)
  have i : entry x 0 (-38) t 1=v := by
    dsimp only [entry]
    rw [f,state,port,z,d,←same,←same,←same,←same]
    exact (tripleEq (decode (delay (walk q 3))) (y 2) (y 1) (y 0)).trans c.2.2.2.2.2
  have bound : delay (walk q 3)≤2 := by unfold delay;split <;> first | omega | split <;> omega
  have q₁ : output x 0 (-38) t 1=applyBit u s := by
    rw [handoff b (by decide),e,a]
  refine ⟨a,e,i,d,?_,?_,q₁,?_⟩
  · rw [dateNext,d];omega
  · rw [dateNext,d,f];omega
  rw [handoff b (by decide),i,q₁]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
