import Rule30.BobbinPinSensor

/-! Single-site diagnostics. An operand edit reproduces the entire future of the other input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

open QueueVeto.Frontier.Trace (edit)

def trial (a b : Bool) := edit (row a b) gate (point gate pin)

theorem editAt (x : Row) (s : Nat) (j : Int) :
    view (edit x s (point s j) s) s=CyclicScan.Duet.change (view (run x s) s) j true := by
  funext i
  rw [edit,if_neg (by omega),Nat.sub_self,run,view]
  by_cases e : i=j
  · rw [e,CyclicScan.Duet.change.bit,CyclicScan.Duet.change.bit];rfl
  rw [CyclicScan.Duet.change.other _ _ _ (by unfold point;omega),
    CyclicScan.Duet.change.other _ _ _ e];rfl

theorem testAt (a b : Bool) : view (trial a b gate) gate=altered a b := by
  rw [trial,editAt,physical];rfl

theorem veto (a b : Bool) : Reports (trial a b) (!(a && b)) := by
  apply signal
  · intro t l
    rw [Fires,trial,edit,if_pos l]
    exact prior _ _ _ l
  · intro k
    simp only [trial,edit,if_neg (show ¬gate+k<gate by omega),Nat.lt_irrefl,
      if_false,Nat.sub_self,run,Nat.add_sub_cancel_left]
  · rw [testAt];exact (reversed _ _).1
  rw [testAt];exact (reversed _ _).2

theorem switch (a b c d : Bool) (j : Int)
    (e : (j=pin+1 ∧ c=(!a) ∧ d=b) ∨ (j=pin+2 ∧ c=a ∧ d=(!b))) (k : Nat) :
    edit (row a b) openAt (point openAt j) (openAt+k)=run (row c d) (openAt+k) := by
  have g : view (edit (row a b) openAt (point openAt j) openAt) openAt=
      view (run (row c d) openAt) openAt := by
    rw [editAt,physical,physical]
    funext i
    by_cases x : i=pin+1
    · subst i
      rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · rw [CyclicScan.Duet.change.bit,(literal _ _).2.2.1,(literal _ _).2.2.1,Bool.xor_true]
      rw [CyclicScan.Duet.change.other _ _ _ (by omega),(literal _ _).2.2.1,(literal _ _).2.2.1]
    by_cases y : i=pin+2
    · subst i
      rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · rw [CyclicScan.Duet.change.other _ _ _ (by omega),(literal _ _).2.2.2,(literal _ _).2.2.2]
      rw [CyclicScan.Duet.change.bit,(literal _ _).2.2.2,(literal _ _).2.2.2,Bool.xor_true]
    rw [CyclicScan.Duet.change.other _ _ _ (by rcases e with h|h <;> omega),twoSites a b c d i x y]
  have h : edit (row a b) openAt (point openAt j) openAt=run (row c d) openAt := by
    funext i
    have r := congrFun g (i-↑openAt+base)
    rw [view,view,show point openAt (i-↑openAt+base)=i by unfold point;omega] at r
    exact r
  rw [run_add,←h]
  simp only [edit,if_neg (show ¬openAt+k<openAt by omega),Nat.lt_irrefl,
    if_false,Nat.sub_self,run,Nat.add_sub_cancel_left]

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
