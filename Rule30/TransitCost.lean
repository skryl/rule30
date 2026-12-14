import Rule30.TransitCompiler
import Rule30.TransitDyadic
import Rule30.TransitCatalog
import Rule30.StripBits

/-!
A finite exterior realizing all actions on m bits must have
exponential width. Each target j+2 can independently use any truth
table on its first j data bits. These choices are made in descending
target order, so every table is applied to the original data.
-/
namespace Rule30.Transit.Time
open Arithmetic StripBits

def lookup (c j : Nat) : Controlled.Test := fun x => c.testBit (2^j-1 + number x j)

theorem lookup_small (c j : Nat) : Controlled.Small j (lookup c j) := by
  intro x y e
  have q : number x j = number y j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [number,number,e j (by omega),ih (fun _ h => e _ (by omega))]
  unfold lookup
  rw [q]

def tables (c m : Nat) : Nat → Word
  | 0 => []
  | n+1 => (Controlled.Compact.compile n (lookup c n) (lookup_small c n)).word m ++ tables c m n

theorem tables_correct (c m n : Nat) (h : n+2 ≤ m) (a : Tape) (i : Nat) (hi : i < m) :
    scan (tables c m n) a i =
      if 2 ≤ i ∧ i < n+2 then a i ^^ lookup c (i-2) a else a i := by
  induction n generalizing a with
  | zero =>
    rw [if_neg (by omega)]
    rfl
  | succ n ih =>
    let z := scan ((Controlled.Compact.compile n (lookup c n) (lookup_small c n)).word m) a
    have val (r : Nat) (lt : r < m) : z r = if r=n+2 then a r ^^ lookup c n a else a r :=
      Controlled.Compact.computes _ _ _ _ _ _ lt
    rw [tables,scan_append,ih (by omega)]
    change (if _ then z i ^^ lookup c (i-2) z else z i) = _
    by_cases p : 2 ≤ i ∧ i < n+2
    · have eq : Agree (i-2) z a := by
        intro r lr
        rw [val r (by omega),if_neg (by omega)]
      rw [if_pos p,if_pos (by omega),lookup_small _ _ _ _ eq,val _ hi,if_neg (by omega)]
    rw [if_neg p,val _ hi]
    by_cases e : i=n+2
    · subst i
      rw [if_pos rfl,if_pos (by omega),Nat.add_sub_cancel]
    rw [if_neg e,if_neg (by omega)]

theorem address {k j : Nat} (h : j < 2^k-1) :
    ∃ i, i < k ∧ ∃ a : Tape, 2^i-1 + number a i = j := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases p : j < 2^k-1
    · obtain ⟨i,t,a,v⟩ := ih p
      exact ⟨i,by omega,a,v⟩
    let u := j-(2^k-1)
    have lt : u < 2^k := by unfold u;rw [Nat.pow_succ] at h;omega
    have eq : number u.testBit k = u := by
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases b : r < k
      · exact label _ _ _ b
      · have l := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt b)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _ _) l),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt l)]
    exact ⟨k,by omega,u.testBit,by rw [eq];unfold u;omega⟩

theorem distinct {k u v : Nat}
    (lt : u < v) (le : v < 2^(2^k-1)) :
    ¬ Equivalent (k+2) (tables u (k+2) k) (tables v (k+2) k) := by
  intro q
  apply Nat.ne_of_lt lt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j < 2^k-1
  · obtain ⟨i,t,a,e⟩ := address b
    have h := q a (i+2) (by omega)
    rw [tables_correct _ _ _ (by omega) _ _ (by omega),tables_correct _ _ _ (by omega) _ _
      (by omega),if_pos (by omega),if_pos (by omega),Nat.add_sub_cancel] at h
    unfold lookup at h
    rw [e] at h
    exact (show ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b=c by decide) _ _ _ h
  have l := Nat.lt_of_lt_of_le le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt b))
  rw [Nat.testBit_lt_two_pow l,Nat.testBit_lt_two_pow (Nat.lt_trans lt l)]

theorem trunc {m l p r : Nat} {x : X} (s : Short x l) (a : Plan (l+m) p r) (t : Nat) :
    Equivalent m (path x (t%2^p)) (path x t) := by
  intro b i hi
  have small : Short (data m b x) (l+m) := by
    intro j hj
    simp only [data,if_neg (show ¬j<m by omega)]
    exact s _ (by omega)
  have e := a.period small
  have q : steps (data m b x) t = steps (data m b x) (t%2^p) := by
    conv => lhs;rw [← Nat.mod_add_div t (2^p),Nat.add_comm,steps_add,return_mul _ _ e]
  rw [steps_data,steps_data] at q
  have atSite := congrArg (fun y : X => y.val (m-1-i)) q
  simpa only [data,if_pos (show m-1-i<m by omega),show m-1-(m-1-i)=i by omega] using atSite.symm

/-- Every additional truth-table bit consumes an independent bit
of the available time index. -/
theorem cost {k l q r : Nat} {x : X} (s : Short x l) (p : Plan (l+(k+2)) q r)
    (full : ∀ w, ∃ t, Equivalent (k+2) (path x t) w) :
    2^k-1 ≤ q := by
  let w (i : Nat) := tables i (k+2) k
  let t (i : Nat) := Classical.choose (full (w i))
  let f (i : Nat) := (t i)%2^q
  have hit (i : Nat) : Equivalent (k+2) (path x (f i)) (w i) :=
    (trunc s p _).trans (Classical.choose_spec (full (w i)))
  have b (i : Nat) : f i < 2^q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨i,j,lt,le,e⟩ := Cascade.duplicate _ _ b
  apply Nat.le_of_not_gt
  intro bad
  have d : 2^(q+1) ≤ 2^(2^k-1) := Nat.pow_le_pow_right (by decide) bad
  rw [Nat.pow_succ] at d
  have h : 0 < 2^q := Nat.pow_pos (by decide)
  have l : j < 2^(2^k-1) := by omega
  apply distinct (k:=k) lt l
  have u := (hit i).symm
  rw [e] at u
  exact u.trans (hit j)

theorem lower {k l : Nat} {x : X} (s : Short x l)
    (full : ∀ w, ∃ t, Equivalent (k+2) (path x t) w) :
    2^(k+1) ≤ l+(k+2) + (l+(k+2)).log2 + 4 := by
  obtain ⟨q,r,p,h⟩ := logarithmic (n:=l+(k+2)) (by omega)
  have := cost s p full
  rw [Nat.pow_succ];omega

theorem thirteen {l : Nat} {x : X} (s : Short x l)
    (full : ∀ w, ∃ t, Equivalent 13 (path x t) w) :
    4076 ≤ l := by
  apply Nat.le_of_not_gt
  intro no
  have e : Short x 4075 := fun i h => s _ (by omega)
  obtain ⟨q,r,p,h⟩ := practical (n:=4075+13) (by decide) (by decide)
  have c := cost (k:=11) e p full
  omega

end Rule30.Transit.Time
