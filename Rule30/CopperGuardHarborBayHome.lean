import Rule30.CopperGuardHarborBayShield

/-! Every sealed phase is again sealed ten ticks later. The
same one-bit input is therefore available at every future phase. -/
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

def Locked (x : Row) := Cap x 0 0 ∧ Seal x

theorem Locked.atHome (h : Locked x) : word x 1 10=live false := by
  rw [←trunc x (show 10≤31 by decide),h.2.1]
  decide

theorem Locked.ready (h : Locked x) : Ready x :=
  ⟨h.1,(register.mp h.atHome).1⟩

theorem Locked.reset (h : Locked x) :
    x 10=false ∧ operand x=492 ∧ result x 0=some false := by
  have p := (register.mp h.atHome).2
  have z : word x 1 19=block%2^19 := by rw [←trunc x (show 19≤31 by decide),h.2.1]
  rw [show 19=10+9 by decide,join,h.atHome] at z
  change live false+1024*operand x=_ at z
  have e : operand x=492 := by simp [live,block] at z;omega
  refine ⟨p,e,?_⟩
  change command (operand x) (x 10)=_
  rw [e,p]
  decide +kernel

theorem Locked.returns (h : Locked x) (k : Nat) : Locked (sample x k) := by
  have v : ∀ i≤31,sample x k i=x i := by
    intro i l
    rw [sample,h.2.active h.1 (10*k) i l,(translated h.1 h.2.1) i l]
    exact phase (by omega) _
  have u : word (sample x k) 1 31=block := by
    rw [←h.2.1]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases b : i<31
    · rw [word_bit _ _ b,word_bit _ _ b]
      exact v _ (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  refine ⟨(h.ready.boot.every k).1,u,?_⟩
  have y : Cap (sample x k) 31 8 := (h.2.active h.1 (10*k)).phase (by omega)
  have e : Cap (step (sample x k)) 31 9 := (h.2.active h.1 (10*k+1)).phase (by omega)
  have g : Cap (step (step (sample x k))) 31 10 :=
    (h.2.active h.1 (10*k+2)).phase (by omega)
  have m : step (step (sample x k)) 31=clock 10 := g.center
  rw [step,e _ (by decide),e.center,step] at m
  change localRule (ground 9 1) (clock 9)
    (localRule (sample x k 31) (sample x k 32) (sample x k 33))=clock 10 at m
  rw [y.center] at m
  cases f : sample x k 32 || sample x k 33
  · unfold localRule at m
    rw [f] at m
    exact False.elim ((by decide : ¬(ground 9 1 ^^ (clock 9 || (clock 8 ^^ false)) = clock 10)) m)
  rfl

end Bay

end Rule30.Copper.GuardHarbor
