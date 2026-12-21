import Rule30.BobbinRelayRailTwinStageRaceGuardRun

/-!
The 32-ray converter from a fifteen-tick train to an alternating
drive. A single fixed word works for all counts and for either marker.
Its two seeds are consecutive phases of one physical receiver.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

def seed (a : Bool) : Nat := if a then 0x5413699f else 0xabeba99f
def idle (a : Bool) := digits (if a then "121212121212121" else "212121212121212")
def stop (a : Bool) :=
  digits (if a then "1212121212121212121212122" else "2121212121212121212121200")

theorem runTable (a : Bool) :
    Repeat.manyBits pulse (seed a) % 2^32=seed (!a) ∧
    examine 30 (seed a) [] pulse.reverse (idle a)=true ∧
    (idle a).length=15 := by
  cases a <;> decide +kernel

theorem stopTable (a b : Bool) :
    examine 30 (seed a) [] (Turn.lead b) (stop a)=true ∧
    (stop a).length=25 := by
  cases a <;> cases b <;> decide +kernel

variable {x : Tape} {n i : Nat} {a b : Bool}

theorem terminal (l : 2≤n) (w : Window x n 32 (seed a).testBit)
    (h : Future x n (Turn.lead b)) : Future x (n+32) (stop a) := by
  have e : examine 30 (seed a) (trace x n 4) (Turn.lead b) (stop a) := by
    rw [←(stopTable a b).1]
    cases a <;> cases b <;> rfl
  exact examine_ok l w rfl h e

theorem stage (l : 2≤n) (w : Window x n 32 (seed a).testBit)
    (h : Primed x n pulse (15*(i+1)) (Turn.lead b)) :
    Future x (n+32) (idle a) ∧
    Window (steps x 15) n 32 (seed (!a)).testBit ∧
    Primed (steps x 15) n pulse (15*i) (Turn.lead b) := by
  have z : trace (steps x 15) n 15=pulse :=
    Renew.prefixTrain (r:=1) (AndWave.exactFront h) (by omega)
  have r : Future x n pulse.reverse := by
    change trace (steps x 15) n 15=pulse.reverse.reverse
    rwa [List.reverse_reverse]
  have e : examine 30 (seed a) (trace x n 4) pulse.reverse (idle a) := by
    rw [←(runTable a).2.1]
    cases a <;> rfl
  refine ⟨examine_ok l w rfl r e,?_,Race.consume (r:=1) (by decide) h⟩
  intro k u
  change drop (steps x 15) n k=_
  rw [Repeat.before,z,fillLocalMany (x:=drop x n) (y:=(seed a).testBit) w _ k u,Repeat.many_ok]
  have f := congrArg (fun z : Nat=>z.testBit k) (runTable a).1
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and] using f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
