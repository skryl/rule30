import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstGate

/-! An aligned rank supplies a trigger at every return.
The blank guard returns and the first bit complements
each time. The other nine registers hold their current
values. Every 1024th launch uses all original literals. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Mounted (x : Row) (p : Nat) (o : Int) : Prop where
  mark : Spine.Mark x p o
  clear : guard x 0 o 64

variable {x : Row} {p : Nat} {o : Int} (h : Mounted x p o)
include h

theorem Mounted.fires (m : Nat) : Run x (p*m) o := by
  apply operate
  intro i lo hi
  rw [h.mark.same.times m i (by omega),←Switch.Register.start x]
  exact h.clear i lo hi

theorem Mounted.toggle (m : Nat) :
    read x (p*(m+1)) o 0=(!read x (p*m) o 0) := by
  rw [read,read,Nat.mul_succ,Nat.add_comm,Int.natCast_zero,Int.sub_zero]
  exact h.mark.half _

theorem Mounted.repeat (m d : Nat) (e : d≤9) :
    read x (p*(1024*m)) o d=read x 0 o d := by
  rw [read,read,Switch.Register.start,←Nat.mul_assoc]
  exact (h.mark.same.extend 10).times m _ (by omega)

theorem Mounted.on (m : Nat) :
    first x (p*(1024*m)) o=first x 0 o ∧
    second x (p*(1024*m)) o=second x 0 o := by
  dsimp only [first,second]
  rw [h.repeat m 0 (by decide),h.repeat m 1 (by decide),h.repeat m 2 (by decide),
    h.repeat m 3 (by decide),h.repeat m 4 (by decide),h.repeat m 5 (by decide)]
  exact ⟨rfl,rfl⟩

theorem Mounted.off (e : x o=true) (m : Nat) :
    let t := p*(1024*m+1)
    pulseBit x t o=false ∧ commandBit x t o=false ∧
    read x (t+32) o 9=read x t o 9 := by
  have z := h.fires (1024*m+1)
  have u : first x (p*(1024*m+1)) o=false := by
    dsimp only [first,hit]
    rw [h.toggle,h.repeat m 0 (by decide),read,Switch.Register.start,Int.natCast_zero,
      Int.sub_zero,e]
    rfl
  have f := z.actual.trans u
  have k : commandBit x (p*(1024*m+1)) o=false := by rw [commandBit,f,Bool.false_and]
  exact ⟨f,k,by rw [z.fifth.update,k,Bool.xor_false]⟩

theorem Mounted.lane (m : Nat) (j : Nat) (w : o-9+1<↑j)
    (v : Flow.Beacon x j) {a : Int} (l : Flow.Edge x a) :
    let t := p*m
    Chain x j (o-9) (t+32) ∧
    Flow.output x j (o-9) (t+32) 0=(read x t o 9 ^^ commandBit x t o) := by
  refine ⟨proceeds v w l _,?_⟩
  rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]
  exact (h.fires m).fifth.update

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
