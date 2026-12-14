import Rule30.CompassArchive

/-!
For diagnostics, replace any sequence of measured sites. Every
subsequent pass remains valid. The first different write produces
an exact physical discrepancy that no later writes can remove.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Archive

def force (x : Row) (b : Bool) :=
  run (applyBit (run x 953) 296 b) 1681

def replay (x : Row) (data : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => force (replay x data n) (data n)

variable {x y : Row} {s n : Nat} {data other : Nat → Bool}

theorem one (h : Live x) (p : Packed x 0 s) (b : Bool) :
    Live (force x b) ∧ Packed (force x b) 0 (commit s b) := by
  refine ⟨(h.test 0 b).2,?_⟩
  apply packed_step (j:= -1681) (t:=1681) (s:=tagged s b)
  intro i
  rw [tagged_bit,applyBit]
  by_cases e : i=1977
  · subst i
    rw [if_pos (by decide),if_pos rfl]
  rw [if_neg (by omega),if_neg e]
  exact packed_step (h.prepend p) 953 i

theorem replay_ok (h : Live x) (p : Packed x 0 s) (data : Nat → Bool) (k : Nat) :
    Live (replay x data k) ∧ Packed (replay x data k) 0 (log s data k) := by
  induction k with
  | zero => exact ⟨h,p⟩
  | succ k ih => exact one ih.1 ih.2 (data k)

theorem unedited (w k : Nat) :
    replay (input w) (fun i => bitAt (word w i)) k=epoch (input w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replay,ih,force,epoch,epoch,Nat.mul_succ,run_add _ (2634*k) 2634,
        ← measure,run_add _ (2634*k) 953]
    have u (x : Row) : applyBit x 296 (x 296)=x := by
      funext j
      rw [applyBit]
      split
      · congr 1;omega
      rfl
    rw [u,← run_add _ 953 1681]

private theorem before (h : ∀ i<n, data i=other i) :
    replay x data n=replay x other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replay,replay,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem preserve {j : Int} (h : Rightmost x y j) (lo : 0≤j) (a b : Bool) :
    Rightmost (force x a) (force y b) (j+2634) := by
  have u := h.after 953
  have e : Rightmost (applyBit (run x 953) 296 a) (applyBit (run y 953) 296 b) (j+953) := by
    refine ⟨?_,fun i hi => ?_⟩
    · rw [applyBit,applyBit,if_neg (by omega),if_neg (by omega)]
      exact u.1
    rw [applyBit,applyBit,if_neg (by omega),if_neg (by omega)]
    exact u.2 _ hi
  rw [show j+2634=j+953+↑(1681:Nat) by omega]
  exact e.after 1681

theorem permanent (x : Row) (h : ∀ i<n, data i=other i) (d : data n≠other n) (age : Nat) :
    Rightmost (replay x data (n+1+age)) (replay x other (n+1+age)) (address age) := by
  induction age with
  | zero =>
    rw [Nat.add_zero,replay,replay,before h]
    have u (z : Row) : Rightmost (applyBit z 296 (data n)) (applyBit z 296 (other n)) 296 := by
      refine ⟨?_,fun i hi => ?_⟩
      · simpa [applyBit] using d
      rw [applyBit,applyBit,if_neg (by omega),if_neg (by omega)]
    exact (u (run (replay x other n) 953)).after 1681
  | succ age ih =>
    rw [← Nat.add_assoc,replay,replay,
      show (↑(address (age+1)):Int)=↑(address age)+2634 by unfold address;omega]
    exact preserve ih (by omega) _ _

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Archive
