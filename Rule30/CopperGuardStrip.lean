import Rule30.CopperGuardChronology

/-!
Use every physical depth, regardless of the addresses of a panel.
Each records how often the source faces a blank strip of at least
that depth. This is measurable on the current row. Equivalently it
means a westbound probe reaches that depth before its first stop.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Queue (Panel)
open HeadContact (Clear Reaches)

def strip (x : Row) (s : Int) (d : Nat) :=
  x s && (List.range d).all fun i => i==0 || !(x (s-↑i))

theorem facing (x : Row) (s : Int) (d : Nat) :
    strip x s d=true ↔ x s=true ∧ Clear x s d := by
  simp only [strip,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    intro i l r
    have g := (h (s-i).toNat (by omega)).resolve_left (by omega)
    rw [show s-↑(s-i).toNat=i by omega] at g
    exact g
  rintro ⟨a,h⟩
  refine ⟨a,fun i e => ?_⟩
  by_cases u : i=0
  · exact .inl u
  exact .inr (h _ (by omega) (by omega))

theorem flight (x : Row) (s : Int) (d : Nat) (a : x s=true) :
    strip x s d=true ↔ Reaches x s d := by
  rw [facing,HeadContact.reaches_iff a,and_iff_right a]

variable (q : Panel)

theorem order {r j : Nat} : q.distance j≤q.distance r ↔ j≤r := by
  have a := (q.geometry j).2.1
  have b := (q.geometry r).2.1
  by_cases f : j=r
  · subst j;simp
  by_cases h : j<r
  · have := q.decreasing h;omega
  have := q.decreasing (show r<j by omega);omega

theorem roundUp (d : Nat) :
    ∃ j, ∀ r, d≤q.distance r ↔ j≤r := by
  induction d with
  | zero => exact ⟨0,fun r => by simp⟩
  | succ d ih =>
    obtain ⟨j,h⟩ := ih
    have l := (h j).mpr (Nat.le_refl _)
    by_cases e : q.distance j=d
    · refine ⟨j+1,fun r => ?_⟩
      have a := order q (r:=j) (j:=r)
      omega
    refine ⟨j,fun r => ?_⟩
    have a := order q (r:=r) (j:=j)
    have b := h r
    omega

theorem markDepth {d j : Nat} (f : ∀ r, d≤q.distance r ↔ j≤r) (n : Nat) :
    strip (q.stream (n+1)) q.source d=true ↔ 2^j ∣ n+1 := by
  let r := Gray.index n
  obtain ⟨m,g⟩ := Gray.boundary n
  have h : q.touch (q.stream (n+1)) r := by rw [g];exact q.tagged ..
  have z := Copper.corridor q _ _ h.1
  have b (k : Nat) : Clear (q.stream (n+1)) q.source k ↔ k≤q.distance r := by
    constructor
    · intro u
      exact Nat.le_of_not_lt fun e => by
        have v := u (q.tap r) (by have := (q.geometry r).2.1;omega)
          (by have := q.geometry r;omega)
        rw [h.2] at v;contradiction
    exact fun w => z.2.short w
  rw [facing,and_iff_right z.1,b,f,←q.reset,q.blank,and_iff_right z.1,
    ←(q.geometry j).2.1,←Clear,b,order]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
