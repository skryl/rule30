import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowLogicSeed

/-! From tick 33 the first interior output is a permanently
recoverable function of the two literal inputs. Its lower
prefix is common and the output complements after four ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
open Carrier (ray Agree)
open Clock (Returns)

theorem start : Agree 28 (ray (refRow false) 33) (ray (refRow true) 33) := by
  have e : word (code false false) 33 29=word (code false true) 33 29 := by decide +kernel
  exact Fork.same e

theorem cycle (b : Bool) : Returns (refRow b) 29 33 8 := by
  have e : word (code false b) (33+8) 30=word (code false b) 33 30 := by
    cases b <;> decide +kernel
  exact Fork.returns e

theorem packed (b : Bool) (t : Nat) :
    ray (refRow b) t 29=(evolve (code false b) t).testBit 29 :=
  atRay (code false b) t 29

theorem small : ∀b : Bool,∀i : Fin 8,
    ray (refRow b) (33+i.val) 29=((!decide (i.val=0 ∨ i.val=2 ∨ i.val=3 ∨ i.val=5)) ^^ b) := by
  simp only [packed]
  decide +kernel

theorem periodic (b : Bool) (u : Nat) :
    ray (refRow b) (33+u) 29=ray (refRow b) (33+u%8) 29 := by
  have g := ((cycle b).later (Nat.le_add_right 33 (u%8))).times (u/8) 29 (Int.le_refl _)
  rwa [Nat.add_assoc,Nat.mod_add_div] at g

theorem coupled : Fanout.Coupled (refRow false) (refRow true) 29 33 2 := by
  have e : ∀i : Fin 8,ray (refRow false) (33+i.val) 29≠ray (refRow true) (33+i.val) 29 ∧
      ray (refRow false) (33+((i.val+4)%8)) 29=(!ray (refRow false) (33+i.val) 29) := by
    simp only [packed]
    decide +kernel
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u l
    rw [show u=33+(u-33) by omega,periodic false,periodic true]
    exact (e ⟨(u-33)%8,by omega⟩).1
  · intro u l
    let j := u-33
    have v : u=33+j := by unfold j;omega
    rw [v,show 33+j+2*2=33+(j+4) by omega,periodic false (j+4),
      periodic false j,show (j+4)%8=(j%8+4)%8 by omega]
    exact (e ⟨j%8,by omega⟩).2
  intro u l
  rw [show u=33+(u-33) by omega,Carrier.add,Carrier.add]
  exact start.after _

theorem output (a b : Bool) (n : Nat) :
    ray (seed a b) (33+8*n) 29=q a b := by
  rw [interior a b _ _ (by unfold edge;omega),(cycle _).times n _ (Int.le_refl _)]
  rw [packed]
  cases a <;> cases b <;> decide +kernel

theorem opposite (a b : Bool) (n : Nat) :
    ray (seed a b) (37+8*n) 29=(!q a b) := by
  rw [interior a b _ _ (by unfold edge;omega),
    ((cycle _).later (show 33≤37 by decide)).times n _ (Int.le_refl _)]
  rw [packed]
  cases a <;> cases b <;> decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Logic
