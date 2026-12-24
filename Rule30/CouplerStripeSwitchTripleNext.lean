import Rule30.CouplerStripeSwitchTripleGate

/-! Each output pair is a second actual command. One preserves
a distinction between old bits and the other overwrites it. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000
open Carrier (ray)

def before (m : Input) := ((!A m) && B m,!(A m || B m))
def after (m : Input) := (A m || B m || C m,A m || B m)
def keeps (p : Bool × Bool) := evaluate p false≠evaluate p true

theorem modes (m : Input) :
    (keeps (before m) ↔ (A m || B m)=true) ∧
    (keeps (after m) ↔ (A m || B m)=false) := by
  unfold keeps before after evaluate
  cases A m <;> cases B m <;> cases C m <;> decide

theorem commands (m n : Input) :
    code m=code n ↔ before m=before n ∧ after m=after n := by
  unfold code before after
  cases A m <;> cases B m <;> cases C m <;> cases A n <;> cases B n <;> cases C n <;> decide

theorem acts (m : Input) (n : Nat) :
    let t := 296+14*n
    let u := 300+14*n
    let x := field m
    ray x (t+2) 285=evaluate (before m) (ray x (t+1) 285) ∧
    ray x (u+2) 285=evaluate (after m) (ray x (u+1) 285) ∧
    (keeps (before m) ↔ ¬keeps (after m)) := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := outputs m n
  refine ⟨?_,?_,?_⟩
  · rw [show 296+14*n+2=296+14*n+1+1 by omega,Carrier.advance,
      show (285:Int)-2=283 by decide,show (285:Int)-1=284 by decide,a,b]
    rfl
  · rw [show 300+14*n+2=300+14*n+1+1 by omega,Carrier.advance,
      show (285:Int)-2=283 by decide,show (285:Int)-1=284 by decide,c,d]
    rfl
  rw [(modes m).1,(modes m).2]
  cases (A m || B m) <;> decide

theorem old (m : Input) :
    (frame m 297).testBit 145=((!A m) && B m) ∧
    (frame m 301).testBit 145=(!(A m || B m || C m)) := by
  cases m
  decide +revert +kernel

theorem restored (m : Input) (n : Nat) :
    ray (field m) (296+14*n+2) 285=(!(A m || B m)) ∧
    ray (field m) (300+14*n+2) 285=(!(A m || B m)) := by
  have f := old m
  rw [←actual,←actual] at f
  obtain ⟨a,b,_⟩ := acts m n
  rw [a,b,show 296+14*n+1=297+14*n by omega,show 300+14*n+1=301+14*n by omega,
    ((cycle m).later (t:=297) (by decide)).times n 285 (by decide),
    ((cycle m).later (t:=301) (by decide)).times n 285 (by decide)]
  change ray (field m) 297 285=_ ∧ ray (field m) 301 285=_ at f
  rw [f.1,f.2]
  unfold evaluate before after
  cases A m <;> cases B m <;> cases C m <;> decide

end Rule30.WriteChain.Switch.Triple
