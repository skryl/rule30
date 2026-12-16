import Rule30.PentaTollEastStrikeGridMemory

/-! One grant at an authorized slot suffices. From that slot onward
the receiver emits a physical pair every 524288 ticks, even if all
later pickups vanish or are unrelated to the original grant. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Latch
open Memory (pickup register write test event)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def program : Memory.Program := fun k => if k%14=5 then (5,14) else (5,10)
def install := Memory.install program false 0 14
def granted (x : Row) (j : Nat) : Prop := j%14=5 ∧ run x (524288*j+69193) 220=true

theorem periodic : Controller.Repeats program 0 14 := by
  refine ⟨by decide,fun i _ => ?_⟩
  simp only [program,Nat.add_mod_right]

theorem behavior (x : Row) (k : Nat) (q : Bool) :
    (write (program k) q (pickup x k)=true ↔ q=true ∨ granted x k) ∧
    test (program k) q (pickup x k)=write (program k) q (pickup x k) := by
  have a : ∀u b, write (5,14) u b=(u || b) ∧ test (5,14) u b=(u || b) :=
    by decide +kernel
  have b : ∀u v, write (5,10) u v=u ∧ test (5,10) u v=u := by decide +kernel
  by_cases h : k%14=5
  · simp [program,granted,pickup,h,(a _ _).1,(a _ _).2]
  simp [program,granted,h,(b _ _).1,(b _ _).2]

theorem retained (x : Row) (k : Nat) :
    register program x false k=true ↔ ∃j,j<k ∧ granted x j := by
  induction k with
  | zero => simp [register]
  | succ k ih =>
    rw [register,(behavior x k _).1,ih]
    constructor
    · rintro (⟨j,l,g⟩|g)
      · exact ⟨j,by omega,g⟩
      exact ⟨k,by omega,g⟩
    rintro ⟨j,l,g⟩
    by_cases e : j=k
    · subst j;exact .inr g
    exact .inl ⟨j,by omega,g⟩

theorem active (x : Row) (k : Nat) :
    event program x false k=true ↔ ∃j,j≤k ∧ granted x j := by
  rw [event,(behavior x k _).2,←register,retained]
  simp only [Nat.lt_succ_iff]

theorem east (u : List Bool) (j : Int) (l : 8≤j) :
    install.row u j=u[(j-8).toNat]?.getD false := Memory.east periodic false u j l

theorem contact (u : List Bool) (k : Nat) :
    run (install.row u) (524288*k+69556) (-8)=true ↔ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [install,((Memory.unedited periodic false u).1 k).2.2.2,active]

theorem words (u : List Bool) (t : Nat) :
    pair (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j := by
  rw [install,(Memory.unedited periodic false u).2.2 t]
  simp only [active]

theorem permanent (u : List Bool) (t : Nat) :
    single (install.row u) t ↔ ∃k,t=524288*k+70515 ∧ ∃j,j≤k ∧ granted (install.row u) j :=
  ((Memory.unedited periodic false u).2.1 t).trans (words u t)

theorem forever (u : List Bool) :
    (∃j,granted (install.row u) j) ↔
    ∃n,∀k,n≤k → single (install.row u) (524288*k+70515) := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,fun k l => (permanent u _).mpr ⟨k,rfl,j,l,h⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨_,_,j,_,g⟩ := (permanent u _).mp (h n (by omega))
  exact ⟨j,g⟩

end Rule30.Penta.Toll.East.StrikeGrid.Latch
