import Rule30.PulseOrbit

/-!
Spatial periodicity follows from an equality between two translated
half-lines at different times. Any finite right context determines
the next bit on their left by Rule 30's left permutivity.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

def eventuallyRepeats (y : Row) := ∃ (a : Int) (p : Nat), 0<p ∧ ∀ j<a, y (j-p)=y j

def extract (y : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | n+1 => (y j).toNat+2*extract y (j+1) n

theorem extract_bound (y : Row) (j : Int) (n : Nat) : extract y j n<2^n := by
  induction n generalizing j with
  | zero => simp [extract]
  | succ n ih =>
    have h := ih (j+1)
    have := Bool.toNat_le (y j)
    rw [extract,Nat.pow_succ];omega

theorem same_window {y : Row} {j k : Int} {n : Nat} (h : extract y j n=extract y k n) :
    ∀ v, j≤v → v<j+n → y v=y (v+(k-j)) := by
  induction n generalizing j k with
  | zero => intro v lo hi;omega
  | succ n ih =>
    intro v lo hi
    rw [extract,extract] at h
    by_cases e : v=j
    · rw [e,show j+(k-j)=k by omega]
      cases a : y j <;> cases b : y k <;> simp [a,b] at h ⊢ <;> omega
    have a := Bool.toNat_le (y j)
    have b := Bool.toNat_le (y k)
    rw [show k-j=k+1-(j+1) by omega]
    exact ih (j:=j+1) (k:=k+1) (by omega) _ (by omega) (by omega)

theorem finite_unique {x y : Row} {j : Int} {n : Nat}
    (h : ∀ k, j<k → k≤j+2*n → x k=y k) (v : frame x n j=frame y n j) :
    x j=y j := by
  induction n with
  | zero => simpa [origin] using v
  | succ n ih =>
    have e (k : Int) (lo : j<k) (hi : k≤j+2) : frame x n k=frame y n k :=
      light_cone (fun r _ _ => h _ (by omega) (by omega))
    rw [add,add,tick,tick,e (j+1) (by omega) (by omega),e (j+2) (by omega) (by omega)] at v
    exact ih (fun _ a b => h _ a (by omega))
      ((show ∀ a b c : Bool, (a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ v)

theorem half_period {y : Row} (a b d : Nat) (cut : Int) (hd : 0<d)
    (rule : ∀ j<cut, frame y a j=frame y b (j+d)) : eventuallyRepeats y := by
  let w := 2*a+2*b+d
  let f := fun n : Nat => extract y (cut-1-n) w
  obtain ⟨i,l,lt,_,eq⟩ := Cascade.duplicate (2^w) f (fun _ => extract_bound _ _ _)
  let j0 := cut-1-↑i
  let p := l-i
  have early : j0<cut := by unfold j0;omega
  have pos : 0<p := by unfold p;omega
  refine ⟨j0,p,pos,?_⟩
  have all (n : Nat) : ∀ j, j0-↑n≤j → j<j0+↑w → y j=y (j-p) := by
    induction n with
    | zero =>
      intro j lo hi
      have z := same_window (j:=cut-1-↑i) (k:=cut-1-↑l) (n:=w) eq j
        (by unfold j0 at lo;omega) hi
      rw [show j+(cut-1-↑l-(cut-1-↑i))=j-↑p by unfold p;omega] at z
      exact z
    | succ n ih =>
      intro j lo hi
      by_cases prev : j0-↑n≤j
      · exact ih _ prev hi
      have patch (k : Int) (lo : j<k) (hi : k≤j+↑w) :
          y k=shift y (-↑p) k := by
        rw [shift,show k+ -↑p=k-↑p by omega]
        exact ih _ (by omega) (by omega)
      have right : frame y b (j+d)=frame (shift y (-↑p)) b (j+d) := by
        apply light_cone
        intro k lo hi
        exact patch _ (by omega) (by unfold w;omega)
      have left : frame y a j=frame (shift y (-↑p)) a j := by
        rw [rule _ (by omega),right,move,move,shift,shift,rule _ (by omega),
          show j+↑d+ -↑p=j+ -↑p+↑d by omega]
      rw [show j-↑p=j+ -↑p by omega]
      exact finite_unique (fun k u v => patch _ u (by unfold w;omega)) left
  intro j hj
  exact (all (j0-j).toNat j (by omega) (by omega)).symm

variable {p q : Program} {x : Bool} {y : Row} {i h : Nat}

theorem material_eq (d : Nat) (e : ∀ t, 991*t≤d → p (i+t)=q (h+t)) :
    material p i d=material q h d := by
  induction d using Nat.strongRecOn generalizing i h with
  | ind d ih =>
    have h0 := e 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [material.eq_1 p i d,material.eq_1 q h d,h0]
    split
    · rfl
    · have a : material p (i+1) (d-width (q h))=material q (h+1) (d-width (q h)) := by
        apply ih _ (by unfold width at *;omega)
        intro t u
        rw [show i+1+t=i+(t+1) by omega,show h+1+t=h+(t+1) by omega]
        exact e _ (by unfold width at *;omega)
      rw [a]
      congr 3
      funext j
      split
      · split
        · exact ih _ (by omega) (fun _ t => e _ (by omega))
        rfl
      rfl

set_option exponentiation.threshold 5000 in
theorem blank (p : Program) (x : Bool) (j : Int) (h : 19≤j) :
    initRow p x j=false := by
  have b := lag_bound x
  rw [initRow,if_neg (by omega),packedRow]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show approachWord<2^4750 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem more (p : Program) (m l : Nat) (pos : 0<l) :
    cost width p m<cost width p (m+l) := by
  have extraSlots (n : Nat) : cost width p m+n≤cost width p (m+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc m n 1,cost];have : 0<width (p (m+n)) := by unfold width;omega
                   omega
  have := extraSlots l;omega

theorem Active.periodic (a : Active p 0 x y) (m l : Nat) (pos : 0<l)
    (rep : ∀ n, m≤n → p (n+l)=p n) : eventuallyRepeats y := by
  have gap := more p m l pos
  apply half_period (cost ticks p (m+l)) (cost ticks p m)
    (cost width p (m+l)-cost width p m) (-2457-↑(cost width p (m+l))) (by omega)
  intro j lo
  let k := j+↑(cost width p (m+l))
  have b : k< -2457 := by unfold k;omega
  have u := (a.orbit (m+l)).2 _ b
  have v := (a.orbit m).2 _ b
  rw [stage,shift,show k+ -↑(cost width p (m+l))=j by unfold k;omega] at u
  rw [stage,shift,show k+ -↑(cost width p m)=
      j+↑(cost width p (m+l)-cost width p m:Nat) by unfold k;omega] at v
  rw [u,v]
  exact material_eq _ (fun t _ => by
    rw [show m+l+t=m+t+l by omega];exact rep _ (by omega))

end Rule30.Rotor.Front.Pulse
