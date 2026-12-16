import Rule30.PentaTollSwiftMemory

/-! Compactness at one fixed western program phase. A single eastern
tail is approached through arbitrarily long silent runs on the given
orbit. The limiting tail need not be periodic or computable. -/
namespace Rule30.Penta.Toll.Swift.Idle
set_option Elab.async false
variable {p : Program} {d : Nat} {x y z : Row} {n m : Nat}

def Near (n : Nat) (x y : Row) := ∀i : Int,i<↑n → x i=y i

theorem Near.later (a : Near n x y) (t : Nat) {i : Int} (l : i+↑t<↑n) :
    run x t i=run y t i := by
  apply Decidable.byContradiction
  intro h
  obtain ⟨j,b,g⟩ := EyeLatch.follows h
  have := EyeLatch.bounds g
  exact b (a _ (by omega))

/-- The approximants are actual slot boundaries aligned at phase 0. -/
def Dense (x : Row) (p : Program) (d n : Nat) (y : Row) :=
  ∀k,∃i,k≤d*i ∧ (∀u,u<k → receive p x (d*i+u)=false) ∧ Near n y (scene x (d*i))

theorem base (r : Repeats p d) (e : Fits x p)
    (gaps : ∀t n,∃j,t≤j ∧ ∀i,i<n → receive p x (j+i)=false) :
    Dense x p d 0 (supply p 0) := by
  intro k
  obtain ⟨j,l,a⟩ := gaps k (k+d)
  let i := j/d+1
  have h : j≤d*i ∧ d*i≤j+d := by
    have := Nat.div_add_mod j d
    have := Nat.mod_lt j r.1
    unfold i
    rw [Nat.mul_succ]
    omega
  refine ⟨i,by omega,?_,?_⟩
  · intro u b
    rw [show d*i+u=j+(d*i+u-j) by omega,a _ (by omega)]
  intro v b
  have s := r.tape 0 i
  rw [Nat.zero_add] at s
  rw [←s]
  exact ((e.live _).base v (by omega)).symm

def extend (x : Row) (n : Nat) (b : Bool) : Row := fun i => if i=↑n then b else x i

theorem Dense.next (h : Dense x p d n y) :
    ∃z,Dense x p d (n+1) z ∧ Near n y z := by
  have previous (b : Bool) : Near n y (extend y n b) := by
    intro i l
    rw [extend,if_neg (by omega)]
  have more (b : Bool) (u : Row) (a : Near n y u) (l : u ↑n=b) :
      Near (n+1) (extend y n b) u := by
    intro i g
    by_cases f : i=↑n
    · rw [extend,if_pos f,f,l]
    rw [extend,if_neg f,a _ (by omega)]
  by_cases a : Dense x p d (n+1) (extend y n false)
  · exact ⟨_,a,previous _⟩
  unfold Dense at a
  obtain ⟨k,f⟩ := Classical.not_forall.mp a
  refine ⟨_,?_,previous true⟩
  intro j
  obtain ⟨i,l,g,m⟩ := h (max j k)
  refine ⟨i,by omega,fun u b => g u (by omega),more _ _ m ?_⟩
  cases b : scene x (d*i) ↑n
  · exact False.elim (f ⟨i,by omega,fun u s => g u (by omega),more _ _ m b⟩)
  rfl

variable {a : Nat}

noncomputable def chain (h : Dense x p d a y) : (n : Nat) → {z : Row // Dense x p d (a+n) z}
  | 0 => ⟨y,h⟩
  | n+1 => ⟨Classical.choose (chain h n).property.next,
    (Classical.choose_spec (chain h n).property.next).1⟩

theorem nested (h : Dense x p d a y) (l : n≤m) :
    Near (a+n) (chain h n).val (chain h m).val := by
  induction m with
  | zero => rw [show n=0 by omega];exact fun _ _ => rfl
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];exact fun _ _ => rfl
    intro i b
    rw [ih (by omega) i b]
    have g := (Classical.choose_spec (chain h m).property.next).2
    rw [chain]
    exact g i (by omega)

theorem limitFrom (h : Dense x p d a y) : ∃z,Near a y z ∧ ∀n,Dense x p d n z := by
  refine ⟨fun i => (chain h (i+1).toNat).val i,?_,?_⟩
  · intro i l
    exact nested h (Nat.zero_le (i+1).toNat) i l
  intro n k
  obtain ⟨j,l,b,g⟩ := (chain h n).property k
  refine ⟨j,l,b,?_⟩
  intro i b
  exact (nested h (show (i+1).toNat≤n by omega) i (by omega)).trans (g i (by omega))

theorem limit (h : Dense x p d 0 y) : ∃z,∀n,Dense x p d n z := by
  obtain ⟨z,_,l⟩ := limitFrom h
  exact ⟨z,l⟩

end Rule30.Penta.Toll.Swift.Idle
