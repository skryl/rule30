import Rule30.FreshWord

/-!
The minimal deviation word tends to infinite length on every
finite interface between the two fixed backgrounds. Each bound K
is visited at most 3,705 times 4^K, counting every individual pass.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

variable {x : Row} {a : Int} {n m k i : Nat} {u v : List Digit}

theorem new_change (b : Blank x) (h : Stock x a) (d : Nat) :
    ∃ j t, d<t ∧ j< -(d:Int) ∧ First x j t := by
  let j := min a 0-2*d-1
  have e := first b j
  have := e.lower h
  exact ⟨j,_,by unfold j at *;omega,by unfold j;omega,e⟩

theorem ground_phase (n : Nat) : frame ground n=frame ground (n%3705) := by
  have m (q t : Nat) : frame ground (t+3705*q)=frame ground t := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ 3705,add,returns,ih]
  simpa only [Nat.mod_add_div] using m (n/3705) (n%3705)

theorem reference (n : Nat) : ref n=ref (n%3705) := by
  have m (q t : Nat) : ref (t+3705*q)=ref t := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,periodic,ih]
  simpa only [Nat.mod_add_div] using m (n/3705) (n%3705)

/-- A completely repeated row with the same background phase would
repeat its already explored region before reaching the next change. -/
theorem fresh_row (b : Blank x) (h : Stock x a) (l : n<m)
    (ph : n%3705=m%3705) (eq : frame x n=frame x m) : False := by
  obtain ⟨j,t,lt,_,c⟩ := new_change b h m
  have f := c.prior (n+(t-m)) (by omega)
  have g : frame ground n=frame ground m := by rw [ground_phase n,ground_phase m,ph]
  rw [add,add,eq,g,← add,← add,show m+(t-m)=t by omega] at f
  exact c.changed f

theorem no_cycle (b : Blank x) (h : Stock x a) (l : n<m) :
    pairAt x n≠pairAt x m := by
  intro e
  have q : GrowingWord.front x n=GrowingWord.front x m := by
    apply GrowingWord.unique (GrowingWord.front_blank b n) (GrowingWord.front_blank b m)
    rw [GrowingWord.front_data,GrowingWord.front_data,e]
  change frame x n=frame x m at q
  have repeat_at (k : Nat) : frame x (n+k*(m-n))=frame x n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,add,ih,← add,
        show n+(m-n)=m by omega]
      exact q.symm
  exact fresh_row b h (m:=n+3705*(m-n)) (by omega) (by omega) (repeat_at 3705).symm

def limit (k : Nat) := 3705*2^(2*k)

theorem digits (b : Blank x) (n : Nat) (hi : i<k) :
    pairAt x n i=pairAt x (n%(2^(2*k))) i := by
  have p (j : Int) (l : -j<↑(2*k:Nat)) :
      frame x (n+i) j=frame x (n%(2^(2*k))+i) j := by
    have z := repeats b _ l (n%(2^(2*k))+i) (n/(2^(2*k)))
    rw [Nat.add_right_comm,Nat.mod_add_div] at z
    exact z
  rw [cells,cells,p _ (by omega),p (-2*↑i) (by omega)]

/-- For K or fewer active digits, the time modulo the joint period
uniquely identifies a visit. -/
theorem unique_visit (b : Blank x) (h : Stock x a)
    (q : Exact x n u) (r : Exact x m v)
    (hu : u.length≤k) (hv : v.length≤k)
    (ph : n%limit k=m%limit k) : n=m := by
  have sub (p : Nat) (d : p ∣ limit k) : n%p=m%p := by
    rw [← Nat.mod_mod_of_dvd n d,← Nat.mod_mod_of_dvd m d,ph]
  have eq : pairAt x n=pairAt x m := by
    funext i
    by_cases l : i<k
    · rw [digits b n l,digits b m l,sub _ (Nat.dvd_mul_left _ _)]
    rw [q.tail _ (by omega),r.tail _ (by omega),reference n,reference m,
      sub _ (Nat.dvd_mul_right _ _)]
  exact Nat.le_antisymm (Nat.le_of_not_lt fun lt => no_cycle b h lt eq.symm)
    (Nat.le_of_not_lt fun lt => no_cycle b h lt eq)

private theorem bounded (P : Nat → Prop) (f : Nat → Nat)
    (inj : ∀ n m, P n → P m → f n=f m → n=m)
    (k : Nat) : ∃ d, ∀ n, d≤n → f n<k → ¬P n := by
  induction k with
  | zero => exact ⟨0,fun n _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ k ih =>
    obtain ⟨d,e⟩ := ih
    by_cases hit : ∃ n, P n ∧ f n=k
    · obtain ⟨m,p,q⟩ := hit
      refine ⟨d+m+1,fun n h l u => ?_⟩
      by_cases z : f n=k
      · have := inj n m u p (z.trans q.symm)
        omega
      exact e n (by omega) (by omega) u
    refine ⟨d,fun n h l u => ?_⟩
    by_cases z : f n=k
    · exact hit ⟨n,u,z⟩
    exact e n h (by omega) u

theorem growth (b : Blank x) (h : Stock x a)
    (w : Nat → List Digit) (spec : ∀ n, Exact x n (w n)) (k : Nat) :
    ∃ d, ∀ n, d≤n → k<(w n).length := by
  obtain ⟨d,e⟩ := bounded (fun i => (w i).length≤k) (fun i => i%limit k)
    (fun n m => unique_visit b h (spec n) (spec m)) (limit k)
  exact ⟨d,fun n l => Nat.lt_of_not_ge (e n l
    (Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))))⟩

theorem grows (k : Nat) : ∃ d, ∀ n, d≤n → k<(word n).length :=
  growth blank stock word physical k

end Rule30.Rotor.Fresh
