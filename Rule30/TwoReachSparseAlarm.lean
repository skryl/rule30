import Rule30.TwoReachSparseRun

/-! An all-tick, once-only moving halt signal with a uniform speed bound. -/
namespace Rule30.Two.Reach.Fast.Sparse
open Feedback.Five.Latch Feedback.Five.Latch.Once
open Ray (Table State)
open First.Resident (enabled)
variable {m : Nat} (p : Table m) (s : State m)

theorem live (h : Nat) : ∃ y, (guide p s h).Live (initial p s) y 4 := by
  obtain ⟨k,e⟩ := First.Resident.last_depth s
  have prev (j : Nat) {y : Row} (g : (guide p s (h+j)).Live (initial p s) y 4) :
      ∃ z, (guide p s h).Live (initial p s) z 4 := by
    induction j generalizing y with
    | zero => exact ⟨_,g⟩
    | succ j ih => rw [← Nat.add_assoc,guide] at g;exact ih g.split.1
  exact prev k (by rw [settled p s e (h+k) (by omega)];exact start p s (h+k))

theorem bounded (h : Nat) :
    hits (initial p s) (tick s (h+1)) ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  obtain ⟨_,g⟩ := live p s (h+1)
  have v := (tracks p s _).detects (by unfold valid;decide : valid 4) g
  rw [duration,won] at v
  exact v.trans (and_iff_right (by decide))

theorem unique {i j : Nat} (a : Once.pulse (initial p s) i) (b : Once.pulse (initial p s) j) : i=j := by
  obtain ⟨_,g⟩ := live p s (i+j+1)
  have v := early s (i+j+1)
  apply (tracks p s _).unique (by unfold valid;decide : valid 4) g _ _ a b <;> rw [duration] <;> omega

theorem exactly (h : Nat) :
    (∃ t, tick s h≤t ∧ t<tick s (h+1) ∧ Once.pulse (initial p s) t) ↔
      First.atStep p s h := by
  constructor
  · rintro ⟨t,l,r,g⟩
    have no (i : Nat) (u : i<h) (e : stopped p (iterateSource (step p) s i)) : False := by
      obtain ⟨j,w,v⟩ := (bounded p s i).mpr ⟨_,Nat.le_refl _,e⟩
      have z := mono s (k:=i+1) (h:=h) (by omega)
      have a := unique p s g v
      unfold tick at l w
      omega
    obtain ⟨k,e,u⟩ := (bounded p s h).mp ⟨t,r,g⟩
    have q : k=h := by
      by_cases lt : k<h
      · exact False.elim (no k lt u)
      omega
    exact ⟨q ▸ u,no⟩
  rintro ⟨e,f⟩
  obtain ⟨t,l,g⟩ := (bounded p s h).mpr ⟨_,Nat.le_refl _,e⟩
  refine ⟨t,?_,l,g⟩
  cases h with
  | zero => exact Nat.zero_le _
  | succ h =>
    apply Nat.le_of_not_lt
    intro b
    obtain ⟨_,k,w⟩ := (bounded p s h).mp ⟨t,b,g⟩
    exact f _ (by omega) w

theorem halts :
    Halts (step p) (stopped p) s ↔ ∃ t, Once.pulse (initial p s) t := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨t,_,v⟩ := (bounded p s h).mpr ⟨_,Nat.le_refl _,g⟩
    exact ⟨_,v⟩
  rintro ⟨t,v⟩
  have b := early s (t+1)
  obtain ⟨i,_,g⟩ := (bounded p s t).mp ⟨t,by unfold tick;omega,v⟩
  exact ⟨i,g⟩

def overhead (m : Nat) := 26*(2*(m+1)+5)*(Pool.choices m)^(m+1)

private theorem size (h : Nat) :
    (pins s h).length≤(2*(m+1)+5)*(candidates s h).length := by
  have aux (u : List (Paths.Path m)) (e : ∀ w∈u, w∈ First.batch s.pc h) :
      (u.flatMap (Stream.path s.pc)).length≤(2*(m+1)+5)*u.length := by
    induction u with
    | nil => simp
    | cons w u ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih (fun a g => e a (List.mem_cons_of_mem _ g)))
        (Stream.cost_path (e _ List.mem_cons_self))
  exact aux _ (fun _ g => (List.mem_filter.mp g).1)

private theorem charged (h : Nat) :
    turns s (h+1)≤5*(h+1)+2*((2*(m+1)+5)*
      ((First.through s.pc h).filter (enabled s m s.pc)).length) := by
  induction h with
  | zero =>
    have b := size s 0
    rw [turns,turns,First.through]
    unfold candidates at b
    omega
  | succ h ih =>
    have b := size s (h+1)
    rw [turns,First.through,List.filter_append,List.length_append,Nat.mul_add (2*(m+1)+5)]
    unfold candidates at b
    omega

theorem linear (h : Nat) :
    65*(h+1)≤tick s (h+1) ∧ tick s (h+1)≤65*(h+1)+overhead m := by
  have b := charged s h
  have v := Nat.mul_le_mul_left (2*(m+1)+5) (First.Resident.batch_bound s h)
  have a := early s (h+1)
  unfold tick overhead
  rw [Nat.mul_assoc 26]
  omega

theorem report (h : Nat) (g : First.atStep p s h) :
    ∃ t, 65*h≤t ∧ t<65*(h+1)+overhead m ∧
      ∀ j, Marker.Kind.first.detector.fires
        (fun i => run (initial p s) j (i-↑(6*j/13))) ↔ j=t := by
  obtain ⟨t,l,r,e⟩ := (exactly p s h).mpr g
  have u := early s h
  refine ⟨t,by unfold tick at l;omega,Nat.lt_of_lt_of_le r (linear s h).2,fun j => ?_⟩
  rw [← Marker.Kind.first.read]
  exact ⟨fun a => unique p s a e,fun a => a.symm ▸ e⟩

end Rule30.Two.Reach.Fast.Sparse
