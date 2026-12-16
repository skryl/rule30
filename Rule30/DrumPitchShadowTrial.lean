import Rule30.DrumPitchShadowRead

/-! Separate one-cell counterfactuals. Suppress the high at launch, or flip the shadow at any blank boundary. The shadow edit preserves the updated carry. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def perturb (x : Row) (m : Nat) := toggle (run x (39*m)) (cell m)
def afterEdit (x : Row) (m v : Nat) : Row :=
  fun i => run (perturb x m) (39*v-39*m) (i-12-18*(v:Int))

theorem edited (x : Row) (m d : Nat) :
    stepBy (toggle (stage x m) 8) d=afterEdit x m (m+d) := by
  have z : toggle (stage x m) 8=
      DrumMirror.Rail.shift (perturb x m) (12+18*(m:Int)) := by
    funext i
    rw [toggle,translated,DrumMirror.Rail.shift,DrumMirror.Rail.shift,perturb,toggle,cell]
    split <;> split <;> first | rfl | omega
  funext i
  rw [stepBy,Recurrent.frame,z,shifted,afterEdit]
  congr 1 <;> omega

theorem ending (n : Nat) (w : Delay) (j u : Nat) (l : u≤w j) :
    waitingAt n w j u+blocks n*(w j-u+1)=beginAt n w (j+1) := by
  rw [waitingAt,grows,length,Nat.add_assoc,← Nat.mul_add,
    show u+1+(w j-u+1)=w j+2 by omega]

theorem launchEnd (n : Nat) (w : Delay) (j k : Nat) (r : Bool) (l : k≤n) :
    let m := issueAt n w j k r
    let d := remainder n k r+blocks n*(w j+1)
    m+1+d=beginAt n w (j+1) ∧ 31+39*d=39*beginAt n w (j+1)-(39*m+8) := by
  dsimp only
  rw [grows,length,Nat.mul_succ (blocks n) (w j+1)]
  have : col r≤4 := by cases r <;> decide
  unfold issueAt remainder blocks
  omega

variable (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (j : Nat)

theorem lampFlip (k : Nat) (l : k≤n) (c : Bool)
    (e : state p q b j=(trialQ (p j).1 c,trialB (p j).1 c)) :
    let x := row p w n q b tail
    let m := issueAt n w j k (p j).1
    let v := beginAt n w (j+1)
    Tern.lamp x m=c ∧ run (Tern.invert x m) (39*v-(39*m+8)) (site v)=(!c) := by
  have z := (epoch p w n q b tail j).entrance
  rw [e] at z
  have a := counterfactual (c:=c) z l
  rw [← stage_add,result,trialBit] at a
  have v := (a.data 11 (by decide)).symm.trans (feedBit ..)
  have h := launchEnd n w j k (p j).1 l
  rw [show (0:Int)+↑(11:Nat)=11 by decide,afterVeto] at v
  change run (Tern.invert _ (issueAt n w j k (p j).1)) _
    (site (issueAt n w j k (p j).1+1+_))=(!c) at v
  rw [h.1,h.2] at v
  refine ⟨?_,v⟩
  rw [emits _ _ _ _ _ _ _ _ l,e]
  exact trialBit _ _

theorem storedFlip (u : Nat) (l : u≤w j)
    (e : (state p q b (j+1)).1=target (p j).1 (p j).2) :
    let x := row p w n q b tail
    let m := waitingAt n w j u
    let v := beginAt n w (j+1)
    run (perturb x m) (39*v-39*m) (site v)=(!Tern.pin x v) ∧
    phaseAt (afterEdit x m v) (Tern.phase (state p q b (j+1)).1) := by
  have z := (epoch p w n q b tail j).waiting l
  have s : capture (p j).1 (p j).2 (state p q b j).1 (state p q b j).2=
      mark (target (p j).1 (p j).2) (state p q b (j+1)).2 := by
    rw [← e];rfl
  rw [s,← stage_add] at z
  have a := shadowFlip z
  rw [edited] at a
  have m := ending n w j u l
  unfold waitingAt at m
  rw [m] at a
  dsimp only
  rw [arrival,e]
  refine ⟨?_,phaseIn (b:=(!(state p q b (j+1)).2)) a.data⟩
  exact (a.data 11 (by decide)).symm.trans (feedBit ..)

end Rule30.DrumPitch.Carry.Shadow
