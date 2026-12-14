import Rule30.TappedDepend

/-!
Control by the initial literal bits. In the synchronized encoding the
data bits are freely chosen, the guard bits have a unique solution and
the map from data to destinations is invertible at each prefix length.
On later rounds the same holds for the changing high register.
-/
namespace Rule30.Ruler.Tapped.Flow

theorem paired (a : Bits) (k l n : Nat)
    (h : OnTime (phase k) n) (v : OnTime (phase l) n) :
    (∀ i<2*n, field a guard k i=field a guard l i) ↔
    (∀ j<n, a k j=a l j) := by
  constructor
  · intro p j lt
    simpa only [even] using p (2*j) (by omega)
  intro p i lt
  let j := i/2
  have below : j<n := by omega
  rcases (show i=2*j ∨ i=2*j+1 by omega) with e|e
  · rw [e,even,even,p j below]
  rw [e,odd,odd]
  exact (h j below).trans (v j below).symm

theorem related (k l n : Nat)
    (h : OnTime (phase k) n) (v : OnTime (phase l) n) :
    (∀ j<n, payload k j=payload l j) ↔
    (∀ j<n, branch k j=branch l j) :=
  ((paired payload k l n h v).symm.trans (raw_sync.prefix_mod _ _ _)).trans
    ((select_sync.prefix_mod k l _).symm.trans (paired branch k l n h v))

theorem restrict {x : Row} {m n : Nat} (s : OnTime x n) (lt : m≤n) :
    OnTime x m := fun i a => s i (by omega)

theorem synchronized_prefix (v w : List Bool) {m : Nat} (hv : m≤v.length) (hw : m≤w.length) :
    (∀ i, (lt : i<m) → v[i]'(by omega)=w[i]'(by omega)) ↔
    (∀ i<m, (issue (load v) i).active=(issue (load w) i).active) := by
  have x := restrict (on_time raw_sync v) hv
  have y := restrict (on_time raw_sync w) hw
  have p := related _ _ m x y
  have a : (∀ i, (lt : i<m) → v[i]'(by omega)=w[i]'(by omega)) ↔
      ∀ i<m, payload (place payload v) i=payload (place payload w) i := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro lt
    rw [←loaded v (by omega : i<v.length),←loaded w (by omega : i<w.length)]
    rfl
  rw [a,p]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro lt
  rw [load,load,run_fixed x (Nat.le_of_lt lt),run_fixed y (Nat.le_of_lt lt)]
  rfl

theorem changed (v w : List Bool) {m : Nat} (hv : m<v.length) (hw : m<w.length)
    (eq : ∀ i, (lt : i<m) → v[i]'(by omega)=w[i]'(by omega)) (ne : v[m]≠w[m]) :
    (∀ i<m, (issue (load v) i).active=(issue (load w) i).active) ∧
      (issue (load v) m).active≠(issue (load w) m).active ∧
      arrival (load v) (m+1)=arrival (load w) (m+1) := by
  have a := (synchronized_prefix v w (m:=m) (by omega) (by omega)).mp eq
  refine ⟨a,?_,(synchronized (on_time raw_sync v) hv).trans
    (synchronized (on_time raw_sync w) hw).symm⟩
  intro bad
  apply ne
  apply (synchronized_prefix v w hv hw).mpr _ m (by omega)
  intro i hi
  by_cases e : i=m
  · rw [e,bad]
  exact a _ (by omega)

def literals (w : List Bool) := word (payload (place branch w)) w.length

theorem canonical (w : List Bool) : load (literals w)=program w := by
  have len : (literals w).length=w.length := List.length_ofFn
  have h := on_time raw_sync (literals w)
  rw [len] at h
  have x := on_time select_sync w
  have p : ∀ j<w.length, payload (place payload (literals w)) j=payload (place branch w) j := by
    intro j lt
    have b := loaded (literals w) (by omega : j<(literals w).length)
    simp only [literals,word,List.getElem_ofFn] at b
    exact b
  have m := (raw_sync.prefix_mod _ _ _).mp ((paired payload _ _ _ h x).mpr p)
  have small := fit payload (literals w)
  rw [len] at small
  rw [Nat.pow_mul,show 2^2=4 by decide,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (fit branch w)] at m
  rw [load,program,m]

def stored (x : Row) (n m i : Nat) := input (round x n m) (2*n+i)

theorem changing (k n : Nat) : Digital (stored (phase k) n) := by
  intro i m
  let s := k+4^n*(35*m)
  let b := 2*n+i
  unfold stored round
  rw [phase_step,phase_step,offset]
  exact (literal.stable (Nat.lt_succ_self b) (s+2^b) 17).trans (literal b s)

theorem control (k n m r b : Nat) :
    (∀ i<b, stored (phase k) n m i=stored (phase k) n r i) ↔
    (∀ i<b, continuation (phase k) n m i=continuation (phase k) n r i) :=
  ((changing k n).prefix_mod m r b).trans (distinct k n m r b).symm

theorem memory (k n m r b : Nat)
    (same : ∀ i<b, stored (phase k) n m i=stored (phase k) n r i)
    (ne : stored (phase k) n m b≠stored (phase k) n r b) :
    (∀ i<b, continuation (phase k) n m i=continuation (phase k) n r i) ∧
    continuation (phase k) n m b≠continuation (phase k) n r b := by
  have a := (control k n m r b).mp same
  refine ⟨a,fun bad => ne ((control k n m r (b+1)).mpr ?_ b (by omega))⟩
  intro i hi
  by_cases e : i=b
  · rw [e,bad]
  exact a _ (by omega)

end Rule30.Ruler.Tapped.Flow
