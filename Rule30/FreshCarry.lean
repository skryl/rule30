import Rule30.FreshGrowth
import Rule30.FreshReceiver

/-!
Follow a carry into the next, as yet untouched, digit. Both symbols
are two cells each on the same physical row. Restoring the carry to
stock just there keeps the entire as yet unread suffix on stock in
that pass. The reference orbit has no such intervention.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal

def walk (y : Row) (k m : Nat) : Digit :=
  (frame y m (-2*↑(k+m:Nat)-1),frame y m (-2*↑(k+m:Nat)))

def restorePair (y z : Row) (k : Nat) : Row :=
  fun j => if j= -2*↑k-1 ∨ j= -2*↑k then z j else y j

theorem along (x : Row) (n k m : Nat) :
    walk (frame x (n+k)) k m=pairAt x n (k+m) := by
  rw [walk,cells,← add,← Nat.add_assoc]

theorem next_cell (x : Row) (k m : Nat) : walk x k (m+1)=
    send (walk x (k+1) m) (walk x k m) := by
  rw [walk,walk,walk,add,tick,tick]
  simp only [send,localRule]
  rw [show k+(m+1)=k+1+m by omega]
  congr 4 <;> omega

theorem replace (y z : Row) (k m : Nat) :
    walk (restorePair y z k) (k+1) m=walk y (k+1) m := by
  have a (j : Int) (e : j+2*m< -2*↑k-1) :
      frame (restorePair y z k) m j=frame y m j :=
    light_cone (fun i _ hi => if_neg (by omega))
  rw [walk,walk,a _ (by omega),a _ (by omega)]

variable {x y z : Row} {n k m : Nat}

theorem no_growth (e : Tail (pairAt x n) (ref n) (k+1))
    (m : Nat) :
    let t := n+1+k
    let q := restorePair (frame x t) (frame ground t) k
    walk q k m=ref (n+1) (k+m) := by
  dsimp only
  induction m with
  | zero =>
    rw [ref,cells,walk,origin]
    simp [restorePair]
  | succ m ih =>
    rw [next_cell,replace,ih,show n+1+k=n+(k+1) by omega,along,e _ (by omega),
      show k+1+m=k+(m+1) by omega]
    exact (relay _ _ _).symm

def FreshAt (x : Row) (n k : Nat) :=
  Tail (pairAt x n) (ref n) (k+1) ∧
    pairAt x (n+1) (k+1)≠ref (n+1) (k+1)

/-- Here a one-bit read always suffices to distinguish the two
outputs. It reads the nonzero predicate or, if this predicate is
unchanged, reads the first bit directly. -/
theorem transmitted (h : FreshAt x n k) :
    let q := pairAt x (n+1) k
    let p := ref (n+1) k
    let a := ref n (k+1)
    let b := pairAt x (n+1) (k+1)
    q≠p ∧ b=send a q ∧
    (((q.1 || q.2)≠(p.1 || p.2) ∧ (a.2 ^^ b.2)=(q.1 || q.2)) ∨
     (q.1≠p.1 ∧ a.2=false ∧ (a.1 ^^ b.1)=q.1)) := by
  have z := h.2
  rw [ref,relay,relay,h.1 _ (by omega)] at z
  have check (a p q : Digit) (e : send a q≠send a p) :
      q≠p ∧ (((q.1 || q.2)≠(p.1 || p.2) ∧ (a.2 ^^ (send a q).2)=(q.1 || q.2)) ∨
      (q.1≠p.1 ∧ a.2=false ∧ (a.1 ^^ (send a q).1)=q.1)) := by
    rcases a with ⟨a,b⟩;rcases p with ⟨c,d⟩;rcases q with ⟨e,f⟩
    decide +revert +kernel
  dsimp only
  rw [relay x n k,h.1 _ (by omega)]
  exact ⟨(check _ _ _ z).1,rfl,(check _ _ _ z).2⟩

theorem onward (h : FreshAt x n k) :
    let t := n+1+k
    let y := frame x t
    let z := frame ground t
    let v := restorePair y z k
    walk y k 0≠walk z k 0 ∧ walk y k 1≠walk z k 1 ∧
    (∀ m, walk y (k+1) m=walk z (k+1) m) ∧
    (∀ m, walk v (k+1) m=walk y (k+1) m) ∧
    (∀ m, walk v k m=walk z k m) := by
  dsimp only
  rw [along,along,along,along]
  refine ⟨(transmitted h).1,h.2,?_,replace _ _ _,?_⟩
  · intro m
    rw [show n+1+k=n+(k+1) by omega,along,along]
    exact h.1 _ (by omega)
  intro m
  rw [along ground]
  exact no_growth h.1 _

/-- The last old digit is genuine data. It is updated by a
permutation selected by the preceding carry. Its output is the
carry that enters the first untouched digit. -/
theorem edge_link {v w : List Digit} (a : Exact x n v) (b : Exact x (n+1) w)
    (old : k+1=v.length) (more : v.length<w.length) :
    pairAt x n k≠ref n k ∧ FreshAt x n k ∧
    pairAt x (n+1) k≠ref (n+1) k := by
  have next : Tail (pairAt x n) (ref n) (k+1) := old.symm ▸ a.tail
  have diff : pairAt x (n+1) (k+1)≠ref (n+1) (k+1) := by
    intro g
    have q (i : Nat) : pairAt x (n+1) (k+1+i)=ref (n+1) (k+1+i) := by
      induction i with
      | zero => exact g
      | succ i ih =>
        rw [← Nat.add_assoc,relay,next _ (by omega),ih]
        exact (relay _ _ _).symm
    have z := b.least (k+1) (fun i e => by
      simpa only [Nat.add_sub_of_le e] using q (i-(k+1)))
    omega
  exact ⟨a.last _ old,⟨next,diff⟩,(transmitted ⟨next,diff⟩).1⟩

end Rule30.Rotor.Fresh
