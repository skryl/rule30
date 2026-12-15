import Rule30.DoubleLiveEncoding
import Rule30.Front

/-!
A fixed local test for each of two unary registers. At a comparison
where both unary inputs still have their sentinel, the next two
occupancy bits are available two ticks apart at the same site. They
will reach the two leftmost control taps of the halt detector.
-/
namespace Rule30.Double.Live
variable {x : Row} {b c : Train}

private def look (a : Train) (t k : Nat) := (pack (fun i => a (t+i)) k).headD false

theorem west_congr (a f : Train) (i t s : Nat)
    (h : ∀ j≤i, a (t+j)=f (s+j)) : west a i t=west f i s := by
  induction i using Nat.strongRecOn generalizing t s with
  | ind i ih =>
    match i with
    | 0 => exact h 0 (by decide)
    | 1 => rw [west,west,h 1 (by decide),show a t=f s from h 0 (by decide)]
    | j+2 =>
      rw [west,west,ih (j+1) (by omega) (t+1) (s+1)
          (by intro k l;rw [Nat.add_assoc,Nat.add_assoc,h _ (by omega)]),
        ih (j+1) (by omega) t s (by intro k l;exact h _ (by omega)),
        ih j (by omega) t s (by intro k l;exact h _ (by omega))]

private theorem look_eq (a f : Train) (t k : Nat) (h : ∀ i≤k, a (t+i)=f (t+i)) :
    west a k t=look f t k := by
  have first (n : Nat) (q : Train) : (pack q n).headD false=west q n 0 := by
    rw [pack_eq,List.ofFn_succ]
    rfl
  rw [look,first]
  apply west_congr
  intro i l
  rw [Nat.zero_add]
  exact h i l

private def pair (p : Bool) : Train := fun n => if n=0 then true else p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem direct : ∀ p q : Bool,
    let a := level (pair p) (pair q)
    look a 0 121=(!p) ∧ look a 2 121=q ∧ look a 0 122=(!p) ∧ look a 0 123=(!q) := by
  decide +kernel

/-- This test is independent of everything after the next two beads
and of the entire positive half-line of the row. -/
theorem Fits.levels (h : Fits x b c) (u : b 0=true) (v : c 0=true) :
    x (-121)=(!b 1) ∧ run x 2 (-121)=c 1 ∧ x (-122)=(!b 1) ∧ x (-123)=(!c 1) := by
  let a := level (pair (b 1)) (pair (c 1))
  have agree (t : Nat) (l : t≤123) : level b c t=a t := by
    have z : t/64=0 ∨ t/64=1 := by omega
    rcases z with g|g <;> simp only [level,a,g,pair,u,v] <;> rfl
  have e (t k : Nat) (l : t+k≤123) : run x t (-↑k)=look a t k :=
    (h.west_at t k).trans (look_eq _ _ _ _ (by intro i g;exact agree _ (by omega)))
  have r := direct (b 1) (c 1)
  exact ⟨(e 0 121 (by decide)).trans r.1,(e 2 121 (by decide)).trans r.2.1,
    (e 0 122 (by decide)).trans r.2.2.1,(e 0 123 (by decide)).trans r.2.2.2⟩

theorem Fits.taps (h : Fits x b c) (u : b 0=true) (v : c 0=true) :
    x (-121)=(!b 1) ∧ run x 2 (-121)=c 1 :=
  ⟨(h.levels u v).1,(h.levels u v).2.1⟩

theorem Fits.zero_tests (i j : Nat) (h : Fits x (unary i) (unary j)) :
    x (-121)=decide (i=0) ∧ run x 2 (-121)=decide (0<j) := by
  have e := h.taps (by simp [unary]) (by simp [unary])
  rw [e.1,e.2]
  by_cases g : i=0
  · subst i;exact ⟨rfl,rfl⟩
  rw [unary,decide_eq_true (show 1≤i by omega),decide_eq_false g]
  exact ⟨rfl,rfl⟩

end Rule30.Double.Live
