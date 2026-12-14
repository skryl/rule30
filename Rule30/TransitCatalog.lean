import Rule30.TransitWave

/-!
A second exact criterion uses only a finite cyclic shift register.
For every n find one order k and one k-bit seed such that the sequence

  v(i+k) = v(i) XOR (v(i+1) OR v(i+2))

contains every n-bit word at positions divisible by k. Reversibility
gives period at most 2^k. There is no a priori bound here on k as
a function of n.
-/
namespace Rule30.Transit
open Arithmetic

def StateCoverage : Prop :=
  ∀ n, ∃ z : X, ∀ y : X, ∃ t, Near n y (steps z t)

theorem Coverage.states (cov : Coverage) : StateCoverage := by
  intro n
  obtain ⟨x,h⟩ := cov n
  refine ⟨data n zero.val x,fun y => ?_⟩
  obtain ⟨w,q⟩ := translate zero.val (reversed n y) n
  obtain ⟨t,e⟩ := h w
  refine ⟨t,?_⟩
  rw [steps_data]
  exact data_agree (fun i hi => (q i hi).trans (e zero.val i hi).symm) _

theorem return_mul (z : X) (p : Nat) (h : steps z p = z) (k : Nat) :
    steps z (p*k) = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,steps_add,ih,h]

theorem StateCoverage.transitive (h : StateCoverage) : Transitive := by
  intro n m x y
  obtain ⟨z,a⟩ := h (n+m)
  obtain ⟨u,q⟩ := a x
  obtain ⟨v,w⟩ := a y
  obtain ⟨p,l,e⟩ := periodic z
  refine ⟨steps z u,p*u+v-u,Near.mono q (by omega),?_⟩
  have bound := Nat.le_mul_of_pos_left u l
  rw [← steps_add,show u+(p*u+v-u)=p*u+v by omega,
    steps_add,return_mul z p e]
  exact Near.mono w (by omega)

theorem physical_iff_states : Physical ↔ StateCoverage :=
  ⟨fun h => (physical_iff_coverage.mp h).states,fun h => physical_iff.mpr h.transitive⟩

def fill (k : Nat) (hk : 2 < k) (a : Tape) (i : Nat) : Bool :=
  if i < k then a i else
    fill k hk a (i-k) ^^ (fill k hk a (i-k+1) || fill k hk a (i-k+2))
termination_by i
decreasing_by all_goals omega

theorem fill_initial (k : Nat) (hk : 2 < k) (a : Tape) (i : Nat) (hi : i < k) :
    fill k hk a i = a i := by
  rw [fill,if_pos hi]

theorem fill_wave (k : Nat) (hk : 2 < k) (a : Tape) : Wave (fill k hk a) k := by
  intro i
  rw [fill,if_neg (by omega),Nat.add_sub_cancel]

private def index (v : Tape) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * index v i n + (v (i+n)).toNat

private theorem index_bound (v : Tape) (n i : Nat) : index v i n < 2^n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    rw [index,Nat.pow_succ]
    cases v (i+n) <;> simp [Bool.toNat] <;> omega

private theorem index_same (v : Tape) (n i j : Nat)
    (e : index v i n = index v j n) (r : Nat) (hr : r < n) : v (i+r) = v (j+r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [index,index] at e
    by_cases last : r = n
    · subst r
      cases a : v (i+n) <;> cases b : v (j+n) <;>
        simp [a,b,Bool.toNat] at e ⊢ <;> omega
    apply ih _ (by omega)
    cases a : v (i+n) <;> cases b : v (j+n) <;>
      simp [a,b,Bool.toNat] at e <;> omega

theorem Wave.period {v : Tape} {k : Nat} (w : Wave v k) (hk : 2 < k) :
    ∃ p, 0 < p ∧ p ≤ 2^k ∧ ∀ i, v (i+p) = v i := by
  obtain ⟨i,j,lt,hj,e⟩ :=
    Cascade.duplicate (2^k) (fun i => index v i k) (index_bound v k)
  let p := j-i
  refine ⟨p,by unfold p;omega,by unfold p;omega,?_⟩
  have d : ∀ r, i ≤ r → r < i+k → v (r+p) = v r := by
    intro r lo hi
    have eq := index_same v k i j e (r-i) (by omega)
    rwa [show i+(r-i)=r by omega,show j+(r-i)=r+p by unfold p;omega,eq_comm] at eq
  have back (s : Nat) (q : ∀ r, s ≤ r → r < s+k → v (r+p)=v r) :
      ∀ r, r < k → v (r+p)=v r := by
    induction s with
    | zero => exact fun r hr => q r (by omega) (by omega)
    | succ s ih =>
      apply ih
      intro r lo hi
      by_cases same : r = s
      · subst r
        have a := q (s+k) (by omega) (by omega)
        rw [show s+k+p=s+p+k by omega,w,w,
          show s+p+1=s+1+p by omega,show s+p+2=s+2+p by omega,
          q (s+1) (by omega) (by omega),q (s+2) (by omega) (by omega)] at a
        exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a=b by decide) _ _ _ a
      · exact q r (by omega) (by omega)
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases small : r < k
    · exact back i d r small
    let s := r-k
    have a := ih s (by unfold s;omega)
    have b := ih (s+1) (by unfold s;omega)
    have c := ih (s+2) (by unfold s;omega)
    rw [show r=s+k by unfold s;omega, show s+k+p=s+p+k by omega,w,w,
        show s+p+1=s+1+p by omega,show s+p+2=s+2+p by omega,a,b,c]

theorem Wave.reduce {v : Tape} {k : Nat} (w : Wave v k) (hk : 2 < k) (t : Nat) :
    ∃ u, u < 2^k ∧ ∀ i, v (i+t*k) = v (i+u*k) := by
  obtain ⟨p,hp,le,per⟩ := w.period hk
  have law (i r : Nat) : v (i+p*r) = v i := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
  refine ⟨t%p,Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) le,fun i => ?_⟩
  have eq : t*k = t%p*k+p*(t/p*k) := by
    rw [← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
  rw [eq,← Nat.add_assoc,law]

/-- A finite test at each chosen order k, with no free temporal controls. -/
def Catalog : Prop :=
  ∀ n, ∃ (k : Nat) (hk : 2 < k) (a : Tape), n ≤ k ∧
    ∀ y : X, ∃ t, t < 2^k ∧ ∀ i, i < n → fill k hk a (i+t*k) = y.val i

theorem StateCoverage.catalog (h : StateCoverage) : Catalog := by
  intro n
  obtain ⟨z,q⟩ := h n
  obtain ⟨p,hp,e⟩ := periodic z
  let k := n+2*p+3
  have hk : 2 < k := by unfold k;omega
  let v := fill k hk z.val
  have w : Wave v k := fill_wave k hk z.val
  refine ⟨k,hk,z.val,by unfold k;omega,fun y => ?_⟩
  obtain ⟨t,u⟩ := q y
  let r := t%p
  have rt : steps z r = steps z t := by
    have a : t=p*(t/p)+r := by unfold r;rw [Nat.add_comm,Nat.mod_add_div]
    conv => rhs;rw [a,steps_add,return_mul _ _ e]
  have hr : r < p := Nat.mod_lt _ hp
  have eq : Near k z (cut v k) := by
    intro i hi
    simp [cut,v,hi,fill_initial]
  obtain ⟨j,lt,d⟩ := w.reduce hk r
  refine ⟨j,lt,fun i hi => ?_⟩
  change v (i+j*k) = y.val i
  have b : Near n (steps z r) (steps (cut v k) r) :=
    Near.steps (Near.mono eq (by unfold k;omega))
  rw [← d i,← w.inside k r i (by unfold k;omega),← b i hi,rt,u i hi]

theorem Catalog.states (h : Catalog) : StateCoverage := by
  intro n
  obtain ⟨k,hk,a,_,q⟩ := h n
  let N := n+2*2^k
  refine ⟨cut (fill k hk a) N,fun y => ?_⟩
  obtain ⟨t,lt,e⟩ := q y
  refine ⟨t,fun i hi => ?_⟩
  rw [(fill_wave k hk a).inside N t i (by unfold N;omega),e i hi]

/-- One finite nonlinear shift-register cycle per width suffices.
Conversely, physical action coverage forces such cycles at every width. -/
theorem physical_iff_catalog : Physical ↔ Catalog :=
  physical_iff_states.trans ⟨StateCoverage.catalog,Catalog.states⟩

end Rule30.Transit
