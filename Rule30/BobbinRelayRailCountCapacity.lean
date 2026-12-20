import Rule30.BobbinRelayRailCountSplit

/-!
A lower bound on any summary between the operand and the independent
query. At size N at least N+1 messages are needed, even allowing an
arbitrary decoder of the complete query tape and permitting arbitrary
answers outside q ≤ i. This is a one-way communication bound for the
specified raw readout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
open RingScan
set_option Elab.async false

def answer (N i q : Nat) := output N (combine N (operand N i) (query N q))

theorem correct {N i q : Nat} (lo : q≤i) (hi : i≤N) : answer N i q=(i==q) := by
  rw [answer,←disjoint,result lo hi]

theorem distinguish {N i j : Nat} (lt : i<j) (hi : j≤N) :
    answer N i i=true ∧ answer N j i=false := by
  rw [correct (Nat.le_refl _) (Nat.le_trans (Nat.le_of_lt lt) hi),
    correct (Nat.le_of_lt lt) hi]
  exact ⟨beq_self_eq_true _,beq_eq_false_iff_ne.mpr (by omega)⟩

theorem lowerBound (N K : Nat) (encode : Tape → Fin K) (decode : Fin K → Tape → Bool)
    (h : ∀ i≤N,∀ q≤i,decode (encode (operand N i)) (query N q)=answer N i q) :
    N<K := by
  by_cases bad : N<K
  · exact bad
  obtain ⟨i,j,lt,hi,e⟩ := Cascade.duplicate K (fun i => (encode (operand N i)).val)
    (fun _ => Fin.isLt _)
  have c : encode (operand N i)=encode (operand N j) := Fin.ext e
  obtain ⟨a,b⟩ := distinguish (N:=N) lt (by omega)
  have t := h i (by omega) i (by omega)
  rw [c,h j (by omega) i (by omega),a,b] at t
  contradiction

theorem unbounded (K : Nat) :
    ¬∃ (encode : Tape → Fin K) (decode : Fin K → Tape → Bool),
      ∀ i≤K,∀ q≤i,decode (encode (operand K i)) (query K q)=answer K i q := by
  rintro ⟨e,d,h⟩
  exact Nat.lt_irrefl _ (lowerBound K K e d h)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
