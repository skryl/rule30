import Rule30.CouplerStripeSelectTrailPhase

/-! Transport a ten-cell prefix across the blank interval. The front moves two indices per tick in the right frame. -/
namespace Rule30.WriteChain.Select.Trail
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance start)

open Plan.Packed (pack pack_bit)

def bits (x : Row) (j : Int) := pack (fun k => x (j+↑k)) 10

theorem packedAt (x : Row) (j : Int) : Match x j (bits x j) 10 := by
  intro k e
  rw [bits,pack_bit,decide_eq_true e,Bool.true_and]

theorem front {x : Row} {j : Int} {t v : Nat} (h : Match (right x t) j v 10)
    (l : right x t (j-2)=false) (u : right x t (j-1)=false) :
    Match (right x (t+1)) (j-2) (shift v) 10 := by
  intro k e
  rw [advance,shift,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,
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

theorem transport (h : Loaded x i n r) (t : Nat) (l : t≤delay n-6) :
    Match (right x t) (port i n-2*↑t) (fly (bits x (port i n)) t) 10 := by
  have e := large n
  induction t with
  | zero => rw [Switch.Register.start,fly];simpa using packedAt x (port i n)
  | succ t ih =>
    rw [fly,show port i n-2*↑(t+1:Nat)=port i n-2*↑t-2 by omega]
    apply front (ih (by omega))
    · exact h.blank t _ (by unfold port;omega) (by omega)
    exact h.blank t _ (by unfold port;omega) (by omega)

theorem arrive (h : Ready x i n r b) (p : Bool)
    (l : x (port i n+2)=p) (u : x (port i n+3)=p) (g : x (port i n+4)=false) :
    phase b p (fly (bits x (port i n)) (delay n-6))=true := by
  let v : Fin 1024 := ⟨bits x (port i n),Plan.Packed.pack_lt _ _⟩
  apply settled v b p _ n
  change inlet b p (bits x (port i n))=true
  have f := packedAt x (port i n)
  rw [inlet,←f 0 (by decide),←f 1 (by decide),←f 2 (by decide),
    ←f 3 (by decide),←f 4 (by decide)]
  simp [h.command.1,h.command.2,l,u,g]

end Rule30.WriteChain.Select.Trail
