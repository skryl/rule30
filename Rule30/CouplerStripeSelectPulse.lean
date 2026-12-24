import Rule30.CouplerStripeSelectProfiles

/-! The incoming pulse uses only the two source cells and
blanks before them. Everything east of them may be arbitrary. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right advance start)
open Plan.Packed (pack pack_bit)

def bits (x : Row) (j : Int) := pack (fun k => x (j+↑k)) 7

theorem packedAt (x : Row) (j : Int) : Match x j (bits x j) 7 := by
  intro k e
  rw [bits,pack_bit,decide_eq_true e,Bool.true_and]

theorem front {x : Row} {j : Int} {t v : Nat} (h : Match (right x t) j v 7)
    (l : right x t (j-2)=false) (u : right x t (j-1)=false) :
    Match (right x (t+1)) (j-2) (move v) 7 := by
  intro k e
  rw [advance,move,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    show j-2+↑k+2=j+↑k by omega,h k e]
  rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with p|p|p
  · subst k
    rw [Int.natCast_zero,Int.add_zero,l,show j-2+1=j-1 by omega,u]
    simp
  · subst k
    rw [show j-2+↑(1:Nat)=j-1 by omega,u,show j-1+1=j+↑(0:Nat) by omega,h 0 (by decide)]
    simp
  rw [show j-2+↑k+1=j+↑(k-1:Nat) by omega,
    show j-2+↑k=j+↑(k-2:Nat) by omega,h _ (by omega),h _ (by omega),
    decide_eq_true p,decide_eq_true (by omega),Bool.true_and,Bool.true_and]

variable {x : Row} {i : Int} {n : Nat} {r : Record} {b : Bool}

theorem Loaded.transport (h : Loaded x i n r) (t : Nat) (l : t≤delay n-6) :
    Match (right x t) (port i n-2*↑t) (travel (bits x (port i n)) t) 7 := by
  have e := large n
  induction t with
  | zero => rw [start,travel];simpa using packedAt x (port i n)
  | succ t ih =>
    rw [travel,show port i n-2*↑(t+1:Nat)=port i n-2*↑t-2 by omega]
    apply front (ih (by omega))
    · exact h.blank t _ (by unfold port;omega) (by omega)
    exact h.blank t _ (by unfold port;omega) (by omega)

theorem Ready.phase (h : Ready x i n r b) :
    form b (travel (bits x (port i n)) (delay n-6))=true := by
  let v : Fin 128 := ⟨bits x (port i n),Plan.Packed.pack_lt _ _⟩
  have e := large n
  apply settled v b _ _ _ (by omega)
  · exact ((packedAt _ (port i n) 0 (by decide)).symm.trans
      (by simpa using h.command.1))
  exact (packedAt _ (port i n) 1 (by decide)).symm.trans h.command.2

end Rule30.WriteChain.Select
