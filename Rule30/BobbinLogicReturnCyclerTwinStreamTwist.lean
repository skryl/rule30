import Rule30.BobbinLogicReturnCyclerTwinStreamTest

/-! Between any two retained banks, the same seven-sweep signal
can select a completely arbitrary payload. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [3,4,1,1,1,0,0,1,1,0,0,0,3,1,0,3,3,1,1,1,4,3,4,2,4,3,1,1,4,1,1,1,1,4,2,0,3,1,2,2,0,0,0,0,3,0,0,3,3]
  | false, ⟨1,_⟩ => [3,1,0,1,2,1,1,1,4,0,0,1,1,1,1,4,2,1,0,2,2,0,0,0,2,2,2,0,0,0,4,1,0,1,0,4,0,3,1,2,2,0,0,0,0,3,0,0,3,3]
  | false, ⟨2,_⟩ => [3,1,0,3,1,1,0,0,3,3,3,4,1,1,1,4,3,1,1,2,2,2,2,0,1,0,2,2,1,1,0,1,1,1,2,1,1,1,4,4,3,1,2,2,0,3,0,0,3,3]
  | false, ⟨3,_⟩ => [3,4,3,1,0,3,3,3,4,4,1,1,1,1,2,4,3,1,2,1,2,0,2,2,0,0,0,2,2,1,1,1,4,4,3,1,2,2,0,3,0,0,3,3]
  | false, _ => [3,4,1,1,1,0,0,1,1,0,0,3,1,3,3,3,4,1,1,4,1,1,4,3,1,1,1,0,0,0,0,1,4,0,0,0,1,4,2,2,0,3,1,2,2,0,0,0,0,3,0,0,3,3]
  | true, ⟨0,_⟩ => [3,4,1,1,1,0,0,1,4,2,0,0,0,0,2,2,2,1,2,2,2,2,1,1,1,0,0,0,1,2,1,1,1,0,4,4,3,1,2,2,0,3,0,0,3,3]
  | true, ⟨1,_⟩ => [3,1,0,1,2,1,1,1,4,0,0,3,1,0,2,3,3,1,1,1,0,1,3,3,1,1,1,0,0,0,0,4,0,0,1,2,0,0,0,4,3,0,0,0,0,3,0,0,3,3]
  | true, ⟨2,_⟩ => [3,4,1,1,1,0,0,1,4,2,0,0,0,0,2,2,2,1,2,2,2,2,1,1,1,0,0,0,1,2,1,1,1,4,1,1,2,1,1,1,4,3,1,2,2,0,3,0,0,3,3]
  | true, ⟨3,_⟩ => [3,4,1,0,0,2,0,0,0,1,1,1,4,2,1,0,2,0,0,2,2,1,1,1,4,1,1,1,1,4,0,2,0,0,1,0,0,0,3,1,2,0,0,0,0,3,0,0,3,3]
  | true, _ => [3,1,0,1,2,1,1,1,4,0,0,3,1,0,2,3,3,4,3,1,2,2,2,1,1,1,2,2,4,3,1,0,1,1,0,4,0,1,1,4,4,3,2,2,0,0,0,0,3,0,0,3,3]

theorem letter (a b : Bool) (i : Digit) :
    Sends (path b) (packet a i) (path b) (if a=b then [i] else []) := by
  apply Reel.sound
  cases a <;> cases b <;> decide +revert +kernel

theorem half (a b : Bool) (u : Tape) :
    Sends (path b) (u.flatMap (packet a)) (path b) (if a=b then u else []) := by
  induction u with
  | nil => simp only [List.flatMap_nil,ite_self];exact Sends.empty _
  | cons i u ih =>
    have k := (letter a b i).join ih
    by_cases l : a=b <;> simpa only [List.flatMap_cons,l,if_true,if_false,
      List.nil_append,List.singleton_append] using k

def pair (f : Bool → Tape) :=
  (f false).flatMap (packet false) ++ (f true).flatMap (packet true)

def panel (f : Bool → Tape) := raise (zeros 4) (zeros 4) (pair f)

theorem choose (b : Bool) (f : Bool → Tape) :
    Sends (clock b) (panel f) (clock b) (f b) := by
  apply raised _ _ rfl
  have h := (half false b (f false)).join (half true b (f true))
  cases b <;> simpa [pair] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
