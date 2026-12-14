import Rule30.WatchHeadSplitWalk

/-!
The reversal signal, its use at the following reversal, and its
causal effect on all later decisions. A one-site diagnostic tests
the signal. The ordinary run needs no changes at any time.
-/
namespace Rule30.HeadSplit
open HeadContact
open Ruler (frame)
open PhaseReader (atSite)

theorem width {k : Nat} {v : State} (h : v.Valid k) : 0<k := by
  by_cases a : k=0
  · have b := h.1
    have c := h.2
    rw [a,size,Nat.pow_zero] at c
    omega
  omega

def turnRow (k : Nat) (v : State) (z r : Nat) :=
  frame (encode k v z) ((source k v.sum).period * endpoint k v r)

/-- Zero is reached after moving all available units. At successive
reversals, the first high bit, a real adjacent XOR and the decision
to reach a deeper bit all follow the alternating direction. -/
theorem reversal {k : Nat} {v : State} (h : v.Valid k) (z r : Nat) :
    let e := source k v.sum
    let x := turnRow k v z r
    let d := v.back ^^ odd r
    let a := e.ray k
    read k x = place d 0 v.sum ∧
    read k (frame x e.period) = (read k x).turn ∧
    x a = (!d) ∧ frame x 1 (a-1) = (x (a-1) ^^ !d) ∧
    write x e.site (e.distance k) = d ∧
    (Reaches x e.site (e.distance (k+1)) ↔ d=true) ∧
    e.duration k<e.period ∧ e.duration (k+1)<e.period := by
  let e := source k v.sum
  let n := v.index k z + endpoint k v r
  have a : low k n=0 := (endpoint_spec h z r).1
  have b : direction k n=(v.back ^^ odd r) := (endpoint_spec h z r).2.2
  have t : turnRow k v z r=e.install n := by
    rw [turnRow,encode,Train.forever]
  have u : read k (e.install n) = place (direction k n) 0 v.sum := by
    rw [read_exact h.2,state,a,distribute,Nat.min_zero,Nat.sub_zero]
  have y := on_row h.1 h.2 n
  have q : (read k (e.install n)).available = 0 := by
    rw [read_exact h.2,exhausted h.1];exact a
  dsimp only at y ⊢
  rw [if_pos q] at y
  rw [t,←b]
  have g := first e k n a
  refine ⟨u,y,g.1,action e (width h) n a,g.2.2.1,?_,early _ (by omega),early _ (by omega)⟩
  exact (deep e k n).trans (and_iff_right a)

theorem returned {k : Nat} {v : State} (h : v.Valid k) (z r : Nat) :
    let e := source k v.sum
    let x := turnRow k v z r
    let y := turnRow k v z (r+1)
    let a := e.ray k
    let b := write x e.site (e.distance k)
    y = frame x (e.spacing k) ∧ y a=b ∧
    probe y e.site (e.distance k)=b ∧
    frame y 1 (a-1)=(y (a-1) ^^ b) := by
  let e := source k v.sum
  let n := v.index k z + endpoint k v r
  have a : low k n=0 := (endpoint_spec h z r).1
  have t : turnRow k v z r=e.install n := by rw [turnRow,encode,Train.forever]
  have u : turnRow k v z (r+1)=e.install (n+size k) := by
    rw [turnRow,encode,Train.forever,endpoint,Nat.mul_succ,←Nat.add_assoc v.available,
      ←Nat.add_assoc]
    rfl
  have m := first e k n a
  have o := active e k (n+size k) ((later k n).1.trans a)
  dsimp only
  rw [t,u]
  exact ⟨(e.forever n (size k)).symm,o.read.symm.trans m.2.2.2,m.2.2.2,
    next_action e (width h) n a⟩

private theorem same_read {k s : Nat} (sm : s<size k) {n : Nat} {y : Row}
    (r : ∀ i≥(source k s).ray k, y i=(source k s).install n i) :
    read k y = state k s n := by
  let e := source k s
  have a : e.ray k ≤ 0 := by
    rw [Train.ray,show e.site=0 from rfl]
    omega
  have t : total k y=s := by
    have u : (fun i : Nat => y (i+1)) = fun i : Nat => e.install n (i+1) := by
      funext i
      exact r _ (by change e.ray k≤(i:Int)+1;omega)
    rw [total,u]
    exact total_read sm n
  have b := compatible e r
  have q := reading e k n
  unfold read
  rw [t]
  dsimp only
  rw [b.1,b.2,q.1,q.2]
  rfl

/-- Keep only the higher rays fixed and invert the direction write.
All later decoded balances are exchanged and all directions are
opposite. This includes the very next command. -/
theorem flipped {k s n : Nat} (sm : s<size k) (a : low k n=0)
    {y : Row} (u : keepAbove (source k s) k n y)
    (q : y ((source k s).ray k)=(!direction k n))
    {m : Nat} (p : 0<m) :
    let e := source k s
    let t := e.period*m - e.duration k
    read k (frame y t) = (read k (frame (e.install n) (e.period*m))).mirror := by
  let e := source k s
  have le : e.duration k ≤ e.period*m :=
    Nat.le_trans (Nat.le_of_lt (early s (Nat.le_succ k))) (Nat.le_mul_of_pos_right _ p)
  have g := shifted_launch e a u q (Nat.add_sub_of_le le)
  dsimp only
  rw [Train.forever,read_exact sm,same_read sm g,reflection]

/-- An ordinary one-cell comparison, starting at the write during
any reversal. -/
theorem single_change {k : Nat} {v : State} (h : v.Valid k) (z r : Nat)
    {m : Nat} (p : 0<m) :
    let e := source k v.sum
    let x := turnRow k v z r
    let d := v.back ^^ odd r
    let y := put (run x (e.duration k)) (e.ray k+e.duration k) (!d)
    let t := e.period*m - e.duration k
    read k (frame (atSite y (e.duration k)) t) =
      (read k (frame x (e.period*m))).mirror := by
  let e := source k v.sum
  let n := v.index k z+endpoint k v r
  have a : low k n=0 := (endpoint_spec h z r).1
  have b : direction k n=(v.back ^^ odd r) := (endpoint_spec h z r).2.2
  have t : turnRow k v z r=e.install n := by rw [turnRow,encode,Train.forever]
  have c := change_at e k n (!direction k n)
  dsimp only
  rw [t,←b]
  exact flipped h.2 a c.1 c.2 p

end Rule30.HeadSplit
