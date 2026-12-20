import Rule30.BlankCodeMove

/-!
For three of the four possible induced rules, the half-line of
alternating symbols or the half-line of all ones can reappear on an
arbitrarily long interval, measured from the moving left edge. An old
Rule 30 edge cannot have that much spatial repetition.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {g : Gate} {a : Bool}

theorem Sparse.difference (u : Good g a) (s : Sparse a x) (r : Sparse a y) (j : Int)
    (h : ∀ i, i<j → x i=y i) (t : Nat) :
    (∀ i, i<j → orbit g x t i=orbit g y t i) ∧
    (orbit g x t j ^^ orbit g y t j) = (x j ^^ y j) := by
  induction t with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    refine ⟨fun i hi => ?_,((s.after u t).pass u (r.after u t) j ih.1).trans ih.2⟩
    rw [orbit,orbit,move_at,move_at,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ hi]

theorem Sparse.returns (u : Good g a) (s : Sparse a x) (n : Nat) :
    ∀ i : Int, i<↑n → orbit g x (2^n) i=x i := by
  induction n with
  | zero =>
    intro i hi
    rw [(s.after u _).1 _ (by omega),s.1 _ (by omega)]
  | succ n ih =>
    intro i hi
    have h := (s.after u (2^n)).difference u s n ih (2^n)
    rw [Nat.pow_succ,Nat.mul_two,orbit_add]
    by_cases lt : i<↑n
    · exact (h.1 i lt).trans (ih i lt)
    rw [show i=↑n by omega]
    have k := h.2
    exact (show ∀ a b c : Bool, (a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ k

def stripe (a : Bool) : Row :=
  fun i => decide (0≤i) && (a || decide (i%2=0))

theorem starts (a : Bool) : Center.Edge (stripe a) 0 := by
  refine ⟨by cases a <;> decide, fun i hi => ?_⟩
  rw [stripe,decide_eq_false (by omega)];rfl

theorem simple (a : Bool) : Sparse a (stripe a) := by
  refine ⟨(starts a).2,fun h i hi => ?_⟩
  rw [stripe,h,decide_eq_false (show ¬ i%2=0 by omega)]
  simp

theorem pair (a : Bool) (i : Int) (hi : 0≤i) : stripe a i = stripe a (i+2) := by
  simp [stripe,hi,show 0≤i+2 by omega,Int.add_emod]

theorem reappears (u : Good g a) (n : Nat) (i : Int) (lo : 0≤i) (hi : i+2<↑n) :
    orbit g (stripe a) (2^n) i = orbit g (stripe a) (2^n) (i+2) := by
  rw [(simple a).returns u n _ (by omega),(simple a).returns u n _ hi,pair a i lo]

theorem tiles (hm : 0<m) (u : Good g a) (w : Row) (j : Int) (lo : 0≤j) (hi : j+2<↑n) :
    code m w (orbit g (stripe a) (2^n)) j =
    code m w (orbit g (stripe a) (2^n)) (j+↑(2*m:Nat)) := by
  have pos : 0<(m:Int) := by omega
  have l : 0≤j/↑m := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have h : j/↑m<j+1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by
    have z := Int.mul_le_mul_of_nonneg_left (show 1≤(m:Int) by omega) (show 0≤j+1 by omega)
    rw [Int.mul_one] at z; omega)
  rw [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl,shifted _ _ hm,code,code,reappears u n _ l (by omega)]

theorem no_stripe (f : First m w b) (e : Last m w d) (c : Closed m w)
    (u : Good (gate m w d) a) : False := by
  have l := f.lo
  have r := f.hi
  have hm : 0<m := by omega
  let n := 2*m+8+Center.edgeWidth (2*m)
  let t := m*2^n
  have large : 2*m+8≤t := by
    have z : 2^n≤t := Nat.le_mul_of_pos_left _ hm
    have q : n<2^n := Nat.lt_two_pow_self
    unfold n at *
    omega
  apply (f.edge (starts a)).no_spatial (by omega) large
  intro j hj hk
  have H := moving e c (stripe a) (2^n)
  have eq : ∀ i : Int, run (code m w (stripe a)) t i =
      code m w (orbit (gate m w d) (stripe a) (2^n)) (i+↑t) := by
    intro i
    simpa only [Int.add_sub_cancel,t] using H (i+↑t)
  rw [eq,eq,show j+↑(2*m:Nat)+↑t=j+↑t+↑(2*m:Nat) by omega]
  apply tiles hm u
  · omega
  · unfold n;omega

end Rule30.BlankCode
