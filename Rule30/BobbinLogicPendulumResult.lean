import Rule30.BobbinLogicPendulumCases

/-! Combined statements for one family of literal binary tapes of
length 25 n + 23. The clock and alarm are measured on the same
queue. The five-way selection is performed by the source itself. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open HiddenTile.Ivy.Fifo (line)
open Branch (rank)
set_option Elab.async false

def At (k t : Nat) :=
  Event k t ∧
  (∀n m,n+1=5^k*m →
    High n (t+1) ∧ (∀i,i≤t+2 → front n i=some (tick i)) ∧
    (sample n (t+2)=some (decide (5∣m))) ∧ Picks n t (choice t (phase m*offset t))) ∧
  ∀m j,birth (choice t (phase m*offset t))=birth (choice t (phase j*offset t)) ↔ m%5=j%5

theorem decides {k t : Nat} (h : Event k t) : At k t := by
  refine ⟨h,?_,distinct t h.2⟩
  intro n m e
  have a : n+1=modulus t*m := by rw [modulus,h.1,e]
  have b := (periodic _ _).mpr ⟨m,a⟩
  refine ⟨(high _ _).mpr b,rhythm b,?_,five t n m a⟩
  by_cases z : 5∣m
  · have f : Sync n (t+1) := (periodic _ _).mpr (by
      rw [modulus.succ,if_neg h.2,a];exact Nat.mul_dvd_mul_left _ z)
    rw [decide_eq_true z,following n _ f]
  rw [decide_eq_false z];exact (firstLow h m e z).2

theorem duration (t n : Nat) (h : 5^rank t∣n+1) :
    High n (t+1) ∧ ∀i,i≤t+2 → front n i=some (tick i) := by
  have a := long n t h
  exact ⟨(high _ _).mpr a,rhythm a⟩

theorem survives {n : Nat} (h : Forever n) : ¬∃j,line source (tape n) j=[] := by
  rw [Fifo.halt,install]
  rintro ⟨t,a⟩
  obtain ⟨r,e⟩ := suffix _ _ (h t)
  rw [a] at e
  exact (show tag≠[] by decide) (List.append_eq_nil_iff.mp e.symm).2

def Last (K : Nat) :=
  (∀n,(∀t,sample n t=some true) ↔ 5^K∣n+1) ∧
  (∀n,5^K∣n+1 →
    (∀i,front n i=some (tick i)) ∧ ¬∃j,line source (tape n) j=[]) ∧
  (∀k,k<K → ∃t,At k t)

theorem last {K : Nat} (h : Limit K) : Last K := by
  refine ⟨fun n => (permanent _).trans (h.sync n),?_,?_⟩
  · intro n l
    have f := (h.sync _).mpr l
    exact ⟨fun i => rhythm (f i) i (by omega),survives f⟩
  intro k l
  obtain ⟨t,e⟩ := h.events.mpr l
  exact ⟨_,decides e⟩

theorem result :
    ((∀k,∃t,At k t) ∧ ∀n,∃t,Low n t) ∨ ∃K,4≤K ∧ Last K := by
  rcases dichotomy with h|⟨K,h⟩
  · left
    constructor
    · intro k
      obtain ⟨t,a⟩ := h k
      exact ⟨t,decides a⟩
    intro n
    rcases alternatives 2 (Action.rep block (n+1)) with g|⟨t,d,a⟩
    · exact (h.ends n ((forever n).mpr g)).elim
    exact ⟨t,(low _ _).mpr ⟨d,(alarm _ _ _).mpr a⟩⟩
  exact Or.inr ⟨_,threshold h,last h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
