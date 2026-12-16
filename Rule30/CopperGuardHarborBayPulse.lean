import Rule30.CopperGuardHarborBayReturn
import Rule30.CopperGuardHarborBayHome
/-! A late diagnostic pulse at the register, inside the clock
wall. The first clear leaves a physical memory of that pulse on
the east. No other change is needed to produce the report. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

theorem outside (x : Row) {i : Int} (h : i≠10) : raised x i=x i := by
  rw [raised,if_neg h]

theorem same (x : Row) (i : Int) (n : Nat) (l : i+↑n≤10 ∨ i>10) :
    word (raised x) i n=word x i n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases m : j<n
  · rw [word_bit _ _ m,word_bit _ _ m]
    exact outside x (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Locked.pulse (h : Locked x) : Ready (raised x) ∧ raised x 10=true := by
  refine ⟨⟨?_,(same x 1 9 (by decide)).trans h.ready.2⟩,rfl⟩
  intro i l
  rw [outside x (by omega),h.1 i l]

theorem Locked.start (h : Locked x) : word (raised x) 1 34 ∈ starts := by
  have w : word (raised x) 1 31=0x635fb373 := by
    have e := h.2.1
    rw [show 31=10+21 by decide,join,h.atHome] at e
    rw [show 31=10+21 by decide,join,h.pulse.1.literal,h.pulse.2,
      show (1+(↑(10:Nat)):Int)=11 by decide,same x 11 21 (by decide)]
    change live false+1024*word x 11 21=block at e
    simp [live,block] at e ⊢
    omega
  rw [show 34=31+3 by decide,join,w]
  change 0x635fb373+2^31*word (raised x) 32 3 ∈ starts
  rw [same x 32 3 (by decide)]
  have e := h.2.2
  cases a : x 32 <;> cases b : x 33 <;> cases c : x 34 <;>
    simp [a,b,c,word,starts] at e ⊢

theorem Locked.trigger (h : Locked x) (k : Nat) :
    Stops (raised (sample x k)) 6 ∧ FirstPair (raised (sample x k)) 1 86 := by
  have p := h.returns k
  exact fired p.pulse.1.boot p.start

theorem Locked.feedback (h : Locked x) (k : Nat) :
    let y := sample x k
    Quiet y ∧ y 10=false ∧ raised y 10=true ∧
    operand y=492 ∧ operand (raised y)=492 ∧
    (∀j,sample y j 10=false ∧ operand (sample y j)=492) ∧
    (∀j,j<7 → sample (raised y) j 10=decide (j=0) ∧
      operand (sample (raised y) j)=stream j) ∧
    FirstPair (raised y) 1 86 := by
  have p := h.returns k
  refine ⟨p.2.quiet p.1,p.reset.1,p.pulse.2,p.reset.2.1,
    (same (sample x k) 11 9 (by decide)).trans p.reset.2.1,?_,?_,(h.trigger k).2⟩
  · intro j
    exact ⟨(p.returns j).reset.1,(p.returns j).reset.2.1⟩
  intro j l
  have e := execute p.pulse.1.boot p.start l
  exact ⟨e.2.1,e.2.2.1⟩

end Bay

end Rule30.Copper.GuardHarbor
