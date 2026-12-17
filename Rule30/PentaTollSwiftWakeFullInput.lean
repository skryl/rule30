import Rule30.PentaTollSwiftWakeFullResult

/-!
The two inputs 110 and 111 differ at the one C literal. At tick
one the entire row differs at exactly one generated cell. Every
subsequent difference between these two unedited evolutions is
therefore mediated by that cell, including the change from a
permanently quiet test to infinitely many positive answers.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1600000

def low := seed true true false
def high := seed true true true

theorem input : high=Stream.flip low 3 := by
  funext i
  unfold high low
  rw [finiteSeed,Stream.flip,finiteSeed]
  by_cases e : i=3
  · subst i;decide
  have d : i.toNat≠3 := by omega
  simp [e,literal,d]

theorem sole : run high 1=Stream.flip (run low 1) 4 := by
  rw [input]
  exact isolated (x:=low) (j:=3) (by decide +kernel) (by decide +kernel)

theorem unique : run low 1 4=true ∧ run high 1 4=false ∧
    ∀ i : Int,i≠4 → run low 1 i=run high 1 i := by
  rw [sole]
  exact ⟨by decide +kernel,by decide +kernel,fun i e => ((Stream.single _ _).2 i e).symm⟩

theorem always (t : Nat) :
    run (Stream.flip (run low 1) 4) t=run high (1+t) := by
  rw [←sole,run_add]

theorem report (t : Nat) : ¬threeAlarm low t ∧
    (threeAlarm high t ↔ 34≤t ∧ t%8=2) := by
  simp [low,high,three]

theorem shifted (s t : Nat) (h : 1≤s) :
    let z := Stream.flip (run low 1) 4
    let f := path 28 2
    (run z (s+t) (f (1+s+t))=true ∧ run z (s+t-1) (f (s+t))=false ∧
      run z (s+t-1) (f (s+t)-1)=false ∧ run z (s+t-1) (f (s+t)-2)=false) ↔
    34≤1+s+t ∧ (1+s+t)%8=2 := by
  dsimp only
  rw [always,always,show 1+(s+t)=1+s+t by omega,show 1+(s+t-1)=s+t by omega,
    ←(report (1+s+t)).2,threeAlarm,show 1+s+t-1=s+t by omega]
  exact ⟨fun e => ⟨by omega,e⟩,And.right⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
