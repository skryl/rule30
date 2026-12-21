import Rule30.BobbinLogicReturnCyclerTwinRadius

/-! Any passing finite table with unbounded finite halting times
requires a radix which is a power of five. The bound obtained in
the other cases is existential and need not be extracted by search. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
set_option Elab.async false

variable {n m B : Nat} {p : Table (Fin n)} {u : Program (Fin n)}

theorem uniformTime (a : passes p u) (b : m%5≠0) (f : m ∣ u.radix) (q : Small u m B) :
    ∃N, ∀c, (∃j, HaltsBy p c j) ↔ HaltsBy p c N := by
  let test := ((finUniform n).prod bitUniform).prod
    ((stackUniform (B+1)).prod (stackUniform (B+1)))
  let config := fun x : (Fin n × Bool) × (List Bool × List Bool) =>
    Config.mk x.1.1 x.1.2 x.2.1 x.2.2
  let stops := fun x N => (∃j, HaltsBy p (config x) j) → HaltsBy p (config x) N
  have mono : ∀x i j, i≤j → stops x i → stops x j := by
    intro x i j h v e
    have l := v e
    rw [←unbounded a] at l ⊢
    obtain ⟨t,r,s⟩ := l
    exact ⟨t,Nat.le_trans r h,s⟩
  have one (x) : ∃N, stops x N := by
    by_cases e : ∃j, HaltsBy p (config x) j
    · obtain ⟨j,k⟩ := e
      exact ⟨j,fun _ => k⟩
    · exact ⟨0,fun j => False.elim (e j)⟩
  obtain ⟨N,e⟩ := test.2 stops mono (by
    intro x y i h v
    have d (j : Nat) : HaltsBy p (config x) j ↔ HaltsBy p (config y) j :=
      localQuery a b f q h.1.1 h.1.2 h.2.1 h.2.2 j
    rintro ⟨j,k⟩
    exact (d i).mp (v ⟨j,(d j).mpr k⟩)) one
  exact ⟨N,fun c => ⟨e ((c.state,c.head),(c.west,c.east)),fun j => ⟨N,j⟩⟩⟩

theorem bounded (a : passes p u) (e : ¬∃i, u.radix=5^i) :
    ∃N, ∀c, (∃j, HaltsBy p c j) ↔ HaltsBy p c N := by
  have v : 0<u.radix := Nat.lt_of_lt_of_le (by decide : 0<2) a.1
  obtain ⟨d,h,k,f⟩ := (splitRadix v).resolve_left e
  obtain ⟨B,q⟩ := radius u h
  exact uniformTime a k f q

def LongRuns (p : Table (Fin n)) :=
  ∀N, ∃c, (∃j, HaltsBy p c j) ∧ ¬HaltsBy p c N

theorem required (a : passes p u) (e : LongRuns p) : ∃i, u.radix=5^i := by
  apply Classical.byContradiction
  intro k
  obtain ⟨N,h⟩ := bounded a k
  obtain ⟨c,v,d⟩ := e N
  exact d ((h c).mp v)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
