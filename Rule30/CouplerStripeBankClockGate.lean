import Rule30.CouplerStripeBankClockLoad

/-! For a given phase, every encoded word and every width use exactly the same physical gate at rank m, even above the last loaded bit. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {n m s t : Nat} {w : Word}

theorem alignedWord (n : Nat) (w : Word) (t : Nat) :
    observe (encode n w) t=observe seed (date n w+t) := by
  funext i
  rw [observe,observe,position,encode,sameRun]
  rfl

theorem uniformBlock (w : Word) (n k : Nat) (a : ready seed m≤s)
    (b : ready seed m≤t) (c : s%4=t%4) :
    observe (encode n w) (t+k) m=
      (observe (encode n w) t m ^^ block seed s m k (observe (encode n w) t)) := by
  have v := congruent n w
  rw [alignedWord,alignedWord,←Nat.add_assoc]
  exact Degree.evolution defect a (by omega) (by omega) k

theorem uniformPin (w : Word) (n : Nat) (a : ready seed m≤s)
    (b : ready seed m≤t) (c : s%4=t%4) :
    Degree.contact (encode n w) m t (Degree.actual seed s m) := by
  have v := congruent n w
  have e : ready seed m≤date n w+t := by omega
  have f := Degree.driven defect a e (by omega)
  rw [Degree.contact,position,alignedWord,alignedWord,←Nat.add_assoc,encode,sameRun]
  refine ⟨(clock defect m).guard e,f,?_⟩
  rw [←f]
  exact Degree.localWrite defect e

theorem uniformSweep (w : Word) (n : Nat) (a : ready seed (m+1)≤t) (z : Word) :
    ∃k,Degree.visit (encode n w) (m+1) t z k ∧
      ∀r,Degree.visit (encode n w) (m+1) t z r → r=k :=
  Degree.once (seedLike (congruent n w))
    (by rwa [commonStart (congruent n w)]) z

theorem commonCycle (m : Nat) :
    ∃d : Nat,d<4 ∧
      let s := ready seed (m+1)+d
      ∀n : Nat,∀w : Word,Degree.Cycle (encode n w) m s (Degree.actual seed s m) := by
  obtain ⟨d,l,g⟩ := Degree.everyRank defect m
  dsimp only at g
  have a : ready seed m≤ready seed (m+1) := settled defect (Nat.le_succ _)
  refine ⟨d,l,?_⟩
  dsimp only
  intro n w
  exact ⟨g.usesLower,g.full,fun _ => uniformPin w n (by omega) (by omega) (by omega),
    fun _ => uniformSweep w n (by omega)⟩

end Rule30.WriteChain.Bank.ClockLoad
