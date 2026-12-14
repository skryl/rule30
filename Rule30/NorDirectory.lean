import Rule30.NorArchive

/-!
Synchronize the returning NOR answers with the growing stream of
new instructions. Use consecutive pairs of instructions so that
both selection directions occur on a common clock when the tail
is programmed to alternate.
-/
namespace Rule30.NorPacket
open Pulse BlockReturn

variable {k n : Nat}

def period (r : Nat) := delay 3 (512+912*r)
def slot (r : Nat) (b : Bool) := 2*r+b.toNat
def pick : Nat → Nat
  | 0 => 0
  | n+1 => pick n + period (pick n)

theorem pick_lt (h : k < n) : pick k < pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pos : 0 < period (pick n) := Nat.two_pow_pos _
    rw [pick]
    by_cases eq : k=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem pick_mono (h : k ≤ n) : pick k ≤ pick n := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq];omega
  exact Nat.le_of_lt (pick_lt lt)

def visit (k : Nat) (b : Bool) := slot (pick k) b

theorem visit_mono (b : Bool) (h : k ≤ n) : visit k b ≤ visit n b := by
  have := pick_mono h
  unfold visit slot
  omega

theorem aligned (b : Bool) (h : k ≤ n) :
    period (pick k) ∣ 312*(visit n b-visit k b) := by
  induction n with
  | zero =>
    rw [show k=0 by omega]
    simp
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq];simp
    have le : k ≤ n := by omega
    have mon := pick_mono le
    have d : period (pick k) ∣ period (pick n) :=
      Nat.pow_dvd_pow 2 (by omega : 3+(512+912*pick k) ≤ 3+(512+912*pick n))
    have add : visit (n+1) b-visit k b=visit n b-visit k b+2*period (pick n) := by
      unfold visit slot
      rw [show pick (n+1)=pick n+period (pick n) by rfl]
      omega
    rw [add,Nat.mul_add]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd d _) _)

namespace Circuit
variable (m : Circuit)

/-- Even the entire suffix from the read marker to the right
exterior returns. Earlier and later output changes are allowed. -/
theorem returned (b q : Bool) (h : k ≤ n) :
    Above (address q (visit k b)-1) (m.snap q (visit n b)) (m.snap q (visit k b)) := by
  have own (r : Nat) : Above (address q (visit k b)-1)
      (cell (m.snap q (visit k b)) (period (pick k)*r)) (m.snap q (visit k b)) := by
    intro j hj
    have lo : -(↑(512+912*pick k:Nat):Int) ≤ j := by
      unfold visit slot address leftCmd rightCmd at hj
      cases b <;> cases q <;> simp at hj <;> omega
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,period,periodic (m.blank _ _) _ _ _ lo]
      exact ih
  obtain ⟨r,eq⟩ := aligned b h
  have g := m.compatible q (visit_mono b h)
  rw [eq] at g
  exact fun j hj => (g _ hj).trans (own r _ hj)

/-- All selected old instruction pairs display their own stored
NOR answers at the precise ticks of a fresh instruction pair.
At the second phase an actual third site computes b OR (NOT a). -/
theorem simultaneous (b : Bool) (h : k ≤ n) :
    let i := visit k b
    let t := visit n b
    Receipt (m.upper t) (address false i) (m.a i) (m.reg i) ∧
    cell (m.upper t) 1 (address false i-1) = (m.a i || m.reg i) ∧
    Receipt (m.lower t) (address true i) (m.b i) (!m.a i) ∧
    cell (m.lower t) 1 (address true i-1) = (m.b i || !m.a i) := by
  intro i t
  have a := (m.receipt false i).agree (m.returned b false h)
  have z := (m.receipt true i).agree (m.returned b true h)
  exact ⟨a,a.answer,z,z.answer⟩

end Circuit

theorem actual_upper (p : Forward.Program) (s : Bool) (k : Nat) :
    (ordinary p s).upper k = cell (Forward.seed p s) (clock k+10) := by
  have q := (ordinary p s).invariant k
  have h := unchanged10 q
  have a : (ordinary p s).a k = (ordinary p s).reg k := by simp [Circuit.a,ordinary]
  rw [Circuit.upper,Circuit.firstRow,a,h,actual_entry,← run_add]
  rfl

theorem actual_lower (p : Forward.Program) (s : Bool) (k : Nat) :
    (ordinary p s).lower k = cell (Forward.seed p s) (clock k+37) := by
  have h := (ordinary p s).invariant k
  have a : (ordinary p s).a k = (ordinary p s).reg k := by simp [Circuit.a,ordinary]
  have b : (ordinary p s).b k = (ordinary p s).reg k := by simp [Circuit.b,Circuit.a,ordinary]
  rw [Circuit.lower,Circuit.secondRow,a,b,unchanged37 h,unchanged10 h,actual_entry,
    ← run_add,← run_add]
  rfl

/-- The ordinary orbit has no added controls. Both old NOR
answers are recovered at fixed addresses, along with the bit
they test, and the OR read writes to a separate raw site. -/
theorem growing (p : Forward.Program) (s b : Bool) (h : k ≤ n) :
    let i := visit k b
    let t := clock (visit n b)
    let x := Forward.seed p s
    let v := Forward.eval p s i
    Circuit.Receipt (cell x (t+10)) (address false i) v v ∧
    cell x (t+11) (address false i-1) = v ∧
    Circuit.Receipt (cell x (t+37)) (address true i) v (!v) ∧
    cell x (t+38) (address true i-1) = true := by
  have q := (ordinary p s).simultaneous b h
  dsimp only at q
  rw [actual_upper,actual_lower,← Writeback.step_rows,← Writeback.step_rows] at q
  simp only [Circuit.b,Circuit.a,actual_reg,show (ordinary p s).flipFirst = (fun _ => false) by rfl,
    show (ordinary p s).flipSecond = (fun _ => false) by rfl,Bool.xor_false,Bool.or_self] at q
  have or_not : ∀ v : Bool, (v || !v) = true := by decide
  rw [or_not] at q
  exact q

end Rule30.NorPacket
