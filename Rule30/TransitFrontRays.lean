import Rule30.TransitFrontPairs

/-!
Rightmost changes under successive doublings give raw storage bits.
The rightmost change at one delay persists under all future evolution.
Doubling that delay cancels the change and moves the rightmost change
farther left. Such rays exist on every nonempty finite seed.
-/
namespace Rule30.Transit.Front
open Ruler
open Center (Edge)

def Rays (x : Row) (p : Nat) (r : Nat → Int) :=
  ∀ i, Rightmost (frame x (p*2^i)) x (r i)

variable {x : Row} {a b : Int} {p : Nat} {r : Nat → Int}

theorem finite (e : Edge x a) (stop : ∀ j>b, x j=false) (p : Nat) (pos : 0<p) :
    ∃ r, Rays x p r ∧ ∀ i, r i≤b := by
  have diff (i : Nat) : ∃ j, Rightmost (frame x (p*2^i)) x j ∧ j≤b := by
    let u := p*2^i
    have hi : 0<u := Nat.mul_pos pos (Nat.two_pow_pos i)
    have left : frame x u ≠ x := by
      intro eq
      have v := congrFun eq (a-2*↑u)
      rw [frame,show a-2*↑u+↑u=a-↑u by omega,(e.after u).1,e.2 _ (by omega)] at v
      contradiction
    have right (j : Int) (h : j>b) : frame x u j=x j := by
      rw [stop j h]
      induction u generalizing j with
      | zero => rw [origin];exact stop _ h
      | succ u ih =>
        rw [add]
        change localRule (frame x u (j+1-1)) (frame x u (j+1)) (frame x u (j+1+1))=false
        rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl
    obtain ⟨j,w⟩ := exists_rightmost left right
    exact ⟨j,w,Int.le_of_not_gt (fun q => w.1 (right _ q))⟩
  exact ⟨fun i => Classical.choose (diff i),fun i => (Classical.choose_spec (diff i)).1,
    fun i => (Classical.choose_spec (diff i)).2⟩

theorem Rays.shift (h : Rays x p r) (i t : Nat) :
    Rightmost (frame x (t+p*2^i)) (frame x t) (r i) := by
  rw [Nat.add_comm,add]
  exact front (h i) _

theorem Rays.flip (h : Rays x p r) (i t : Nat) :
    frame x (t+p*2^i) (r i) = !frame x t (r i) :=
  (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ (h.shift i t).1

theorem Rays.lower (h : Rays x p r) (i : Nat) : r (i+1)<r i := by
  have f := h.shift i (p*2^i)
  have q := h (i+1)
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two] at q
  rcases Int.lt_trichotomy (r (i+1)) (r i) with a|a|a
  · exact a
  · rw [a] at q
    have toggle : ∀ a b c : Bool, a≠b → b≠c → a=c := by decide
    exact False.elim (q.1 (toggle _ _ _ f.1 (h i).1))
  exact False.elim (q.1 ((f.2 _ a).trans ((h i).2 _ a)))

theorem Rays.earlier (h : Rays x p r) {i j : Nat} (lt : i<j) : r j<r i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst i;exact h.lower _
    exact Int.lt_trans (h.lower _) (ih (by omega))

theorem Rays.upper (h : Rays x p r) (i : Nat) : r i ≤ r 0-(i:Int) := by
  induction i with
  | zero => omega
  | succ i ih => have := h.lower i;omega

theorem Rays.right (h : Rays x p r) (i t d : Nat) {j : Int} (lt : r i<j) :
    frame x (t+p*2^i*d) j = frame x t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,(h.shift i _).2 _ lt,ih]

end Rule30.Transit.Front
