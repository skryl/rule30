import Rule30.TrackSpoolSpindlePortalRun

/-!
Nonpassive parity register. An 89-ray word has two internal states
exchanged by each incoming 15-tick pulse. The outgoing trace is
one fixed 15-tick word in either state. At termination the first
deviation from that word releases the stored bit in both states.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade

def plate (a : Bool) : Nat :=
  if a then 0x16ad73c4e8cf33873503117 else 0x16a052d680a6c5873503117
def clock := digits "212002122121212"
def carrier := clock.reverse
def mark (a : Bool) := if a then digits "220201220" else digits "2012201220"
def tail (a : Bool) := (train carrier [] 4).reverse ++ mark a

theorem ordinary (a : Bool) :
    Repeat.manyBits pulse (plate a) % 2^89=plate (!a) ∧
    examine 87 (plate a) [] pulse.reverse clock=true ∧ clock.length=15 := by
  cases a <;> decide +kernel

theorem final (a b : Bool) :
    examine 87 (plate a) [] (Turn.lead b) (tail a)=true := by
  cases a <;> cases b <;> decide +kernel

theorem history (a : Bool) :
    walk (pulse.take 4) (plate a).testBit 89=carrier.take 4 := by
  cases a <;> decide +kernel

variable {x : Tape} {n i : Nat} {a b : Bool}

theorem depart (l : 2≤n) (w : Window x n 89 (plate a).testBit)
    (h : Future x n (Turn.lead b)) : Future x (n+89) (tail a) := by
  have e : examine 87 (plate a) (trace x n 4) (Turn.lead b) (tail a)=true := by
    rw [←final a b]
    cases a <;> cases b <;> rfl
  exact examine_ok l w rfl h e

theorem advance (l : 2≤n) (w : Window x n 89 (plate a).testBit)
    (h : Primed x n pulse (15*(i+1)) (Turn.lead b)) :
    Future x (n+89) clock ∧
    Window (steps x 15) n 89 (plate (!a)).testBit ∧
    Primed (steps x 15) n pulse (15*i) (Turn.lead b) := by
  have z : trace (steps x 15) n 15=pulse :=
    Renew.prefixTrain (r:=1) (AndWave.exactFront h) (by omega)
  have r : Future x n pulse.reverse := by
    change trace (steps x 15) n 15=pulse.reverse.reverse
    rwa [List.reverse_reverse]
  have e : examine 87 (plate a) (trace x n 4) pulse.reverse clock=true := by
    rw [←(ordinary a).2.1]
    cases a <;> rfl
  refine ⟨examine_ok l w rfl r e,?_,Race.consume (r:=1) (by decide) h⟩
  intro k u
  change drop (steps x 15) n k=_
  rw [Repeat.before,z,fillLocalMany (x:=drop x n) (y:=(plate a).testBit) w _ k u,Repeat.many_ok]
  have f := congrArg (fun z : Nat=>z.testBit k) (ordinary a).1
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and] using f

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
