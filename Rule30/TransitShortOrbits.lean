import Rule30.StripBits
import Rule30.TransitTileWave

/-!
There are exponentially many short cycles. Subexponential growth
of the total number of cycles cannot give transitivity for this
register. The other tests can still use longer cycles.
-/
namespace Rule30.Transit.ShortOrbits
open Arithmetic Capacity

theorem prepare {k : Nat} (hk : 1020 ≤ k) :
    ∃ n p, k = 31*n+33*p+30 ∧ k ≤ 31*n+1020 := by
  let p := (16*(k-30))%31
  have hp : p < 31 := Nat.mod_lt _ (by decide)
  have z : 16*(k-30)=p+31*(16*(k-30)/31) := (Nat.mod_add_div _ _).symm
  exact ⟨(k-30-33*p)/31,p,by omega,by omega⟩

theorem many {k : Nat} (hk : 1020 ≤ k) :
    ∃ (n : Nat) (f : Nat → Tape), k ≤ 31*n+1020 ∧ (∀ x, Wave (f x) k) ∧
      (∀ x i, f x (i+15*k) = f x i) ∧
      ∀ x i, i < n → f x (31*i+30) = x.testBit i := by
  obtain ⟨n,p,q,d⟩ := prepare hk
  let v (x : Nat) := pack p n x.testBit
  have eq (x : Nat) : (v x).length = k := (size _ _ _).trans q.symm
  have gt (x : Nat) : 2 < (v x).length := by rw [eq];omega
  refine ⟨n,fun x => row (v x),d,fun x => ?_,fun x i => ?_,fun x i h => ?_⟩
  · exact eq x ▸ is_wave (pack_closed p n x.testBit) (gt x)
  · simpa only [eq] using cycle (v x) (gt x) i
  · have inside : 31*i+30 < (v x).length := by rw [eq];omega
    have a := start (v x) _ 0 inside
    simp only [Nat.zero_mul,Nat.add_zero] at a
    exact a.trans (bit p n x.testBit i h)

private theorem extend {k : Nat} {a b : Tape} (hk : 2 < k) (x : Wave a k) (y : Wave b k)
    (e : ∀ i, i < k → a i = b i) (i : Nat) : a i = b i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < k
    · exact e _ h
    let j := i-k
    rw [show i=j+k by unfold j;omega,x,y,ih j (by unfold j;omega),
      ih (j+1) (by unfold j;omega),ih (j+2) (by unfold j;omega)]

theorem lower {k b : Nat} {v : Nat → Tape} (hk : 1020 ≤ k) (f : Family k b v) :
    ∃ n, k ≤ 31*n+1020 ∧ 2^n ≤ b*(15*k) := by
  obtain ⟨n,z,q,w,h,u⟩ := many hk
  refine ⟨n,q,?_⟩
  suffices code : ∀ x, ∃ r t, r < b ∧ t < 15*k ∧ ∀ j, v r (t+j) = z x j by
    let R (i : Nat) := Classical.choose (code i)
    let T (i : Nat) := Classical.choose (Classical.choose_spec (code i))
    have E (i : Nat) : R i < b ∧ T i < 15*k ∧ ∀ j, v (R i) (T i+j) = z i j :=
      Classical.choose_spec (Classical.choose_spec (code i))
    let I (i : Nat) := R i*(15*k)+T i
    have lt (i : Nat) : I i < b*(15*k) := by
      have p := Nat.mul_le_mul_right (15*k) (E i).1
      rw [Nat.succ_mul] at p
      have := (E i).2.1
      unfold I
      omega
    obtain ⟨i,j,l,m,eq⟩ := Cascade.duplicate _ I lt
    have first : R i = R j := by
      have no (s t : Nat) (a : I s = I t) (e : R s < R t) : False := by
        have p := Nat.mul_le_mul_right (15*k) e
        rw [Nat.succ_mul] at p
        have := (E s).2.1
        unfold I at a
        omega
      have a : ¬ R i < R j := no i j eq
      have c : ¬ R j < R i := no j i eq.symm
      omega
    have second : T i = T j := by unfold I at eq;rw [first] at eq;omega
    apply Nat.le_of_not_gt
    intro bad
    have jlt : j < 2^n := by omega
    apply Nat.ne_of_lt l
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases p : r < n
    · rw [← u i r p,← u j r p,← (E i).2.2,← (E j).2.2,first,second]
    · have d := Nat.lt_of_lt_of_le jlt
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt p))
      rw [Nat.testBit_lt_two_pow d,Nat.testBit_lt_two_pow (Nat.lt_trans l d)]
  intro x
  obtain ⟨r,t,lt,a⟩ := f.2 _ (StripBits.small (z x) k)
  have pos : 2 < k := by omega
  have shift (s : Nat) : Wave (fun i => v r (s+i)) k := by
    intro i
    simp only [← Nat.add_assoc]
    exact f.1 _ lt _
  have hit (i : Nat) : v r (t+i) = z x i :=
    extend pos (shift t) (w x) (fun j hj => (a _ hj).symm.trans (StripBits.label _ _ _ hj)) i
  have whole (i : Nat) : v r i = v r (i+15*k) := by
    have c := backward (f.1 _ lt) pos t (15*k)
    have start (j : Nat) (_ : j < k) : v r (j+t) = v r (j+t+15*k) := by
      rw [Nat.add_comm j t,Nat.add_assoc,hit,hit,h]
    have sh : Wave (fun j => v r (j+15*k)) k := by
      simpa only [Nat.add_comm (15*k)] using shift (15*k)
    exact extend pos (f.1 _ lt) sh (c start) i
  have add (j m : Nat) : v r (j+15*k*m) = v r j := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,← whole,ih]
  refine ⟨r,t%(15*k),lt,Nat.mod_lt _ (by omega),fun j => ?_⟩
  rw [← add _ (t/(15*k)),Nat.add_right_comm _ j,Nat.mod_add_div,hit]

end Rule30.Transit.ShortOrbits
