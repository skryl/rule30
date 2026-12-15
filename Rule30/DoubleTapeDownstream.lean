import Rule30.DoubleTapeCycles

/-! A finite change whose only changed carry digit is i reaches any
chosen higher digit. Both compared input bands occur on the orbit.
The effect recurs at a fixed sequence of common checkpoints. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler
open Transit.Front (Rays sample find)

variable {x : Row} {t : Nat} {r : Nat → Int}

/-- A second phase matching all the next d digits, with the source
digit complemented. The phase offset is odd in source periods. -/
private theorem pairedPhase (v : Rays x t r) (i u d : Nat) :
    ∃ m, m<2^(d+1) ∧ m%2=1 ∧
      sample x t r i u m 0≠sample x t r i u 0 0 ∧
      ∀ k, 0<k → k≤d → sample x t r i u m k=sample x t r i u 0 k := by
  let w := fun k => (sample x t r i u 0 k ^^ decide (k=0))
  let m := find x t r i u w (d+1)
  obtain ⟨small,same⟩ := v.finds i u (d+1) w
  have changed : sample x t r i u m 0≠sample x t r i u 0 0 := by
    have e := same 0 (by omega)
    change sample x t r i u m 0=w 0 at e
    rw [e]
    simp [w]
  refine ⟨m,small,?_,changed,?_⟩
  · by_cases even : m%2=0
    · have h := v.periodic i u 0 1 (m/2) 0 (by omega)
      rw [show 0+2^1*(m/2)=m by omega] at h
      exact False.elim (changed h)
    omega
  intro k pos le
  exact (same k (by omega)).trans (by simp [w,show k≠0 by omega])

/-- An odd stride crosses the target's two complementary phases.
At least one common checkpoint must distinguish the two starts. -/
private theorem crossing (v : Rays x t r) (i u d m : Nat) (odd : m%2=1)
    (same : sample x t r i u m d=sample x t r i u 0 d) :
    ∃ a, 0<a ∧ a<2^d ∧
      ∀ l : Nat, sample x t r i u (m*a+2^d*l) d≠
        sample x t r i u (m+m*a+2^d*l) d := by
  let q := fun n => sample x t r i u n d
  have last : q (m*2^d)≠q 0 := by
    have h := v.periodic i u (0+2^d) (d+1) (m/2) d (by omega)
    have e : 0+2^d+2^(d+1)*(m/2)=m*2^d := by
      rw [Nat.zero_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm m]
      calc
        _ = 2^d * (1+2*(m/2)) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by rw [show 1+2*(m/2)=m by omega]
    rw [e,v.invert] at h
    unfold q
    rw [h]
    simp
  have step : ∃ a, a<2^d ∧ q (m*a)≠q (m+m*a) := by
    by_cases ex : ∃ a, a<2^d ∧ q (m*a)≠q (m+m*a)
    · exact ex
    have eq (a : Nat) (ha : a≤2^d) : q (m*a)=q 0 := by
      induction a with
      | zero => simp
      | succ a ih =>
        have f : q (m*a)=q (m+m*a) := Classical.byContradiction
          (fun ne => ex ⟨a,by omega,ne⟩)
        rw [Nat.mul_succ,Nat.add_comm (m*a),←f,ih (by omega)]
    exact False.elim (last (eq _ (by omega)))
  obtain ⟨a,ha,e⟩ := step
  have pos : 0<a := by
    by_cases zero : a=0
    · subst a
      simp only [Nat.mul_zero,Nat.add_zero,q] at e
      exact False.elim (e same.symm)
    omega
  refine ⟨a,pos,ha,?_⟩
  intro l
  induction l with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    exact e
  | succ l ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc (m+m*a),v.invert,v.invert]
    exact fun eq => ih (Bool.not_inj eq)

/-- Copy the upper part of a second orbit phase through the chosen
input band. Everything at the target or below it is left alone. -/
def splice (x : Row) (t : Nat) (r : Nat → Int) (i u d m : Nat) : Row := fun j =>
  if r (i+d)<j then frame x (u+t*2^i*m) j else frame x u j

/-- The two possible inputs differ only in the finite interval
r[i+d] < j ≤ r[i]. All named taps but i agree at the start. The
target differs after a finite delay and then at every subsequent
multiple of the target's own half-period from that checkpoint. -/
theorem downstream (v : Rays x t r) (i u d : Nat) (pos : 0<d) :
    ∃ m a : Nat, m<2^(d+1) ∧ m%2=1 ∧ 0<a ∧ a<2^d ∧
      let y := splice x t r i u d m
      let start := frame x u
      let target := r (i+d)
      Rightmost y start (r i) ∧
      (∀ j≤target, y j=start j) ∧
      (∀ k, k≠i → y (r k)=start (r k)) ∧
      (∀ s, ∀ j≥target, frame y s j=frame x (u+t*2^i*m+s) j) ∧
      ∀ l : Nat, let delay := t*2^i*(m*a+2^d*l)
        frame y delay target≠frame start delay target := by
  obtain ⟨m,lt,odd,diff,other⟩ := pairedPhase v i u d
  obtain ⟨a,pa,ha,far⟩ := crossing v i u d m odd (other _ pos (by omega))
  let y := splice x t r i u d m
  have low (j : Int) (hj : j≤r (i+d)) : y j=frame x u j := if_neg (by omega)
  have right (j : Int) (hj : r i<j) : y j=frame x u j := by
    have := v.earlier (show i<i+d by omega)
    rw [show y j=frame x (u+t*2^i*m) j from if_pos (by omega)]
    exact v.right i u m hj
  have high (j : Int) (hj : r (i+d)≤j) : y j=frame x (u+t*2^i*m) j := by
    by_cases eq : j=r (i+d)
    · subst j
      rw [low _ (by omega)]
      simpa [sample] using (other _ pos (Nat.le_refl d)).symm
    exact if_pos (by omega)
  have later (s : Nat) (j : Int) (hj : r (i+d)≤j) :
      frame y s j=frame x (u+t*2^i*m+s) j := by
    rw [add x _ s]
    exact Ruler.same high s j hj
  refine ⟨m,a,lt,odd,pa,ha,⟨?_,right⟩,low,?_,later,?_⟩
  · change y (r i)≠frame x u (r i)
    rw [high _ (Int.le_of_lt (v.earlier (by omega)))]
    simpa [sample] using diff
  · intro k ne
    by_cases small : k<i
    · exact right _ (v.earlier small)
    by_cases large : i+d<k
    · exact low _ (Int.le_of_lt (v.earlier large))
    have h := other (k-i) (by omega) (by omega)
    simp only [sample,show i+(k-i)=k by omega,Nat.mul_zero,Nat.add_zero] at h
    have l : r (i+d)≤r k := by
      by_cases eq : k=i+d
      · simp [eq]
      exact Int.le_of_lt (v.earlier (by omega))
    exact (high _ l).trans h
  intro l
  dsimp only
  rw [later _ _ (by omega),←add]
  have e : u+t*2^i*m+t*2^i*(m*a+2^d*l)=u+t*2^i*(m+m*a+2^d*l) := by
    rw [Nat.add_assoc m,Nat.mul_add _ m,Nat.add_assoc]
  rw [e]
  exact (far l).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
