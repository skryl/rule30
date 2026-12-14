import Rule30.QuickLibraryBraidRun
import Rule30.QuickLibraryMotion
import Rule30.Locality

/-!
A twelve-tick return holds throughout the interior of a strip,
even if the two upper boundary rays have just changed. The margin
on the upper side is exactly the ordinary 24-site light cone.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet Plan.Packed

private theorem alone (p : Nat) (d : Record) (h : p=0 ∨ p=11) :
    evolve (frame d p) 12 % 2^250=frame d p % 2^250 := by
  rcases d with ⟨l,r⟩
  rcases h with rfl|rfl <;> cases l <;> cases r <;> decide +kernel

private theorem linked (p : Nat) (d e : Record) (h : p=0 ∨ p=11) :
    evolve (join 1 274 (frame d p) (frame e p)) 12 % 2^274=frame d p % 2^274 := by
  rcases d with ⟨a,b⟩
  rcases e with ⟨c,d⟩
  rcases h with rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable {x : Row} {j : Int} {s : Tape} {p n : Nat}

private theorem same {d e m : Nat} (a : Has x j 274 d) (b : Has (run x 12) (j+12) m e)
    (eq : e%2^m=d%2^m) (le : m≤274) (z : Int) (lo : j≤z) (hi : z<j+↑m) :
    run x 12 (z+12)=x z := by
  have h := Trace.read b (Nat.le_refl m) eq (z-j).toNat (by omega)
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : (z-j).toNat<m),Bool.true_and,
    a _ (by omega),show j+↑(z-j).toNat=z by omega,show j+12+↑(z-j).toNat=z+12 by omega] at h
  exact h.symm

theorem Strip.interior (h : Strip x j s p n) (phase : p=0 ∨ p=11)
    (z : Int) (lo : foot j n≤z) (hi : z+24<j) :
    run x 12 (z+12)=x z := by
  let i := (j-z-1).toNat/274
  have b : i<n := by unfold i;unfold foot at lo;omega
  have a := h i b
  have k : foot j (i+1)≤z := by unfold foot i;omega
  have e : z<foot j (i+1)+274 := by unfold foot i;omega
  by_cases c : i=0
  · exact same a (a.after 12 (m:=250) (by decide)) (alone _ _ phase) (by decide)
      z k (by unfold foot;omega)
  have u := h (i-1) (by omega)
  rw [show foot j (i-1+1)=foot j (i+1)+↑(274:Nat) by unfold foot;omega] at u
  exact same a ((a.append u).after 12 (m:=274) (by decide)) (linked _ _ _ phase)
    (by decide) z k e

theorem Strip.repeat (h : Strip x j s p n) (phase : p=0 ∨ p=11)
    (z : Int) (u : Nat) (lo : foot j n≤z-↑u) (hi : z+↑u+24<j) :
    run x (u+12) (z+12)=run x u z := by
  have a : run (Carrier.here (run x 12) 12) u z=run x u z := by
    apply light_cone
    intro i low high
    rw [Carrier.here,Int.add_comm]
    exact h.interior phase i (by omega) (by omega)
  rw [Carrier.translated,Carrier.here,Int.add_comm] at a
  rw [Nat.add_comm,run_add]
  exact a

end Rule30.Quick.Seven.Library.Braid
