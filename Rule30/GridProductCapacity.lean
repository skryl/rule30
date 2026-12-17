import Rule30.GridProductReader

/-!
The same operation can be tested after any fixed prefix length of
the form 2L+4. A block of L+1 late observation times then needs at
least L+1 distinct stored summaries, even if the decoder knows all
the dates in advance and can see the entire continuation.
-/
namespace Rule30.Grid.Product.Memory
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Transit.Integrals (pascal)
variable {σ : Type}

def cut (L : Nat) := 2*L+3
def start (m r L : Nat) := beginTime m+cut L+1+r
def waitFor (m r L h : Nat) := 2^h+1-start m r L
def pairAt (L i : Nat) := 2*(L-i)+1

theorem triangle {m r L h i j : Nat} (l : start m r L≤2^h) (e : i≤L) (g : j≤i) :
    let s := waitFor m r L h+j
    pascal (i+s+1) (start m r L+2*s)=decide (i=j) := by
  let s := waitFor m r L h+j
  have b : 2*L+2<start m r L := by unfold start cut;omega
  have small : i+s+1<2^h := by unfold s waitFor;omega
  have d : start m r L+2*s=2^h+(j+s+1) := by unfold s waitFor;omega
  change pascal (i+s+1) (start m r L+2*s)=decide (i=j)
  rw [d,Controlled.Exact.pascal_mod small,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  by_cases a : i=j
  · rw [a,Origin.diagonal,decide_eq_true rfl]
  rw [Transit.Integrals.earlier (by omega),decide_eq_false a]

/-- The bound also applies to decoders with a different table at
each observation time, or an unbounded clock. It only counts the
values reachable at this single common cut. -/
theorem sparse {m r L h n : Nat} {p : Data} (l : start m r L≤2^h)
    (idx : Nat → Nat) (bound : ∀ i≤n,idx i≤L) (strict : ∀ j i,j<i → idx j<idx i)
    (store : Digits → σ) (decode : σ → Nat → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ j≤n, Correct m p r (cut L) (waitFor m r L h+idx j) store decode) :
    n+1≤pool.length := by
  classical
  let x : Digits := fun _ => false
  let v (j : Nat) (q : σ) := if q∈pool then
      vector decode (cut L) (waitFor m r L h+idx j) x q else false
  let t (i : Nat) := test store (pairAt L (idx i)) (idx i) x
  have a (i j : Nat) (e : i≤n) (g : j≤i) : t i (v j)=decide (idx i=idx j) := by
    have hi := bound i e
    have hj : idx j≤idx i := by
      by_cases b : j=i
      · simp [b]
      exact Nat.le_of_lt (strict _ _ (by omega))
    have b : cut L=pairAt L (idx i)+2+2*idx i := by unfold cut pairAt;omega
    have f := parity (ok j (by omega)) (pairAt L (idx i)) (idx i) x b
    have u := triangle l hi hj
    simpa only [t,v,test,cover,if_true] using f.trans u
  apply Rank.bound (n+1) pool v t
  · intro j _ q r
    exact if_neg r
  · intro i
    exact linear _ _ _ _
  · intro i z
    exact (a i i (by omega) (Nat.le_refl i)).trans (decide_eq_true rfl)
  · intro i z j f
    have := strict j i f
    exact (a i j (by omega) (by omega)).trans (decide_eq_false (by omega))

theorem capacity {m r L h : Nat} {p : Data} (l : start m r L≤2^h)
    (store : Digits → σ) (decode : σ → Nat → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ j≤L, Correct m p r (cut L) (waitFor m r L h+j) store decode) :
    L+1≤pool.length :=
  sparse (p:=p) l id (fun _ h => h) (fun _ _ h => h) store decode pool cover ok

/-- The first and last samples in the test window. Both the
measurement site and its clock are independent of the data. -/
theorem dates (m r L h : Nat) (l : start m r L≤2^h) :
    let n := start m r L+2*waitFor m r L h
    n=2^(h+1)+2-start m r L ∧
      ∀ i≤L,n+2*i=start m r L+2*(waitFor m r L h+i) := by
  rw [Nat.pow_succ]
  unfold waitFor
  constructor
  · omega
  intro i _
  omega

/-- Any fixed number of available states eventually fails, even
if all transition and output functions are allowed to depend on
the date. The tape is literal and has finite support in each test. -/
theorem unbounded (m r : Nat) (p : Data) (pool : List σ)
    (store : Nat → Digits → σ) (decode : Nat → σ → Nat → Digits → Bool)
    (cover : ∀ k x,store k x∈pool) :
    ¬∀ k s, Correct m p r k s (store k) (decode k) := by
  intro ok
  let L := pool.length
  have l : start m r L<2^(start m r L) := Nat.lt_two_pow_self
  have g := capacity (p:=p) (Nat.le_of_lt l) (store (cut L))
    (decode (cut L)) pool (cover _) (fun j _ => ok _ _)
  exact Nat.not_succ_le_self _ g

end Rule30.Grid.Product.Memory
