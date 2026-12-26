import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualLiteral

/-! The two output ticks are independent of all three
input pins. The first launch uses a low second guard.
The second waits one extra tick. The same timings recur
in every paired program visit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def time (m : Nat) (s : Bool) := 1048576*m+(if s then 988 else 9180)
def finish (m : Nat) (s : Bool) := 1048576*m+(if s then 993 else 9186)

theorem ready (i a b : Bool) :
    Suffix (panel i a b) 0 (-44) (code (wire i) (data i a b)) := Drive.load _ _ _

theorem visit (i a b : Bool) (m : Nat) (s : Bool) :
    Visit (panel i a b) (time m s) (wire i) (data i a b) s := by
  cases s
  · exact (pairs (ready i a b) m).2
  exact (pairs (ready i a b) m).1

theorem guards (i a b : Bool) (m : Nat) :
    let x := panel i a b
    right x (1048576*m+991) (-40)=false ∧
    right x (1048576*m+9183) (-40)=true ∧
    right x (1048576*m+9184) (-40)=false := by
  let y := panel false false false
  have h : Shared (-40) (panel i a b) y := by
    intro j l
    rw [literal,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have f : Suffix y 0 (-44) 0x10000ef41064 := ready false false false
  have same (n : Nat) : right (panel i a b) (1048576*m+n) (-40)=cell y n (-40) := by
    rw [h.after _ _ (by decide),((loop (ready false false false)).times m).later n _
      (by decide),same]
  obtain ⟨u,v,w⟩ := guardCheck
  dsimp only
  rw [same,same,same]
  have p := f.after 991
  have q := p.after 8192
  exact ⟨(p 4).trans u,(q 4).trans v,(q.one 4).trans w⟩

theorem timed (i a b : Bool) (m : Nat) (s : Bool) :
    date (panel i a b) 0 (-38) (time m s) 2=finish m s := by
  have g := high (ready i a b)
  have y := (visit i a b m s).stamp
  obtain ⟨h,u,v⟩ := guards i a b m
  rw [dateNext,wait,y,show site (-38) 1= -41 by decide]
  cases s
  · have r : Flow.First (panel i a b) (-41) (time m false+3) 1 := by
      constructor
      · intro n l
        rw [show n=0 by omega,Nat.add_zero]
        exact u
      exact v
    rw [Flow.same (Flow.due g (by decide) _) r]
    rfl
  have r : Flow.First (panel i a b) (-41) (time m true+3) 0 :=
    ⟨fun _ l => False.elim (by omega),h⟩
  rw [Flow.same (Flow.due g (by decide) _) r]
  rfl

theorem selected (i a b : Bool) (m : Nat) (s : Bool) :
    let t := finish m s
    Rule30.run (panel i a b) t (-44+↑t)=(!b ^^ ((s == i) && (a ^^ i))) := by
  have u := (visit i a b m s).physical.2
  rw [timed,logic] at u
  exact u

theorem switches (i a b : Bool) (m : Nat) (s : Bool) :
    let t := finish m s
    Rule30.run (panel i (!a) b) t (-44+↑t)=
      (Rule30.run (panel i a b) t (-44+↑t) ^^ (s == i)) := by
  dsimp only
  rw [selected,selected]
  cases i <;> cases a <;> cases b <;> cases s <;> rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
