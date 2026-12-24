import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteOpen

/-!
The first differing digit of the source count gives exactly the first differing tap in the pulse-driven bank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- m is the least digit on which two naturals differ. -/
def Digit (m r s : Nat) :=
  r%2^m=s%2^m ∧ r%2^(m+1)≠s%2^(m+1)

variable {m r s q : Nat}

theorem truncated (l : q<tap m) (r : Nat) : cycle (r%2^m) q=cycle r q := by
  have e (i n : Nat) : cycle (i+2^m*n) q=cycle i q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ((pair m (i+2^m*n)).same q l).trans ih
  have v := e (r%2^m) (r/2^m)
  rw [Nat.mod_add_div] at v
  exact v.symm

theorem uncoupled (g : Digit m r s) (h : 1≤m) :
    Split (cycle r) (cycle s) (tap m) := by
  refine ⟨?_,?_⟩
  · intro q e
    rw [←truncated e r,←truncated e s,g.1]
  intro t
  apply g.2
  apply (residue (d:=0)).mp
  intro q l
  by_cases u : q<m
  · exact (residue (d:=0)).mpr g.1 q u
  rw [show q=m by omega,signal,signal,if_neg (by omega),if_neg (by omega)]
  exact t

theorem low (r : Nat) :
    steps (cycle r) 38 116≠steps (cycle r) 38 117 := by
  have q : ∀i : Fin 8,(preview i.val 10).testBit 116≠(preview i.val 10).testBit 117 :=
    by decide +kernel
  rw [show 38=28+10 by rfl,closeup r 10 116 (by decide),closeup r 10 117 (by decide)]
  exact q ⟨r%8,by omega⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
