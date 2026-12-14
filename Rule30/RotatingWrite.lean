import Rule30.RotatingGrowth

/-!
Two tests of reuse. A diagnostic change to the first mode write
reverses the destination schedule after the long gap. Choosing just
four initial raw cells gives *any* desired address, pair and target
at a selected receipt, while preserving all of that tap's modes.
-/
namespace Rule30.Rotor
open Ruler

variable {x y : Row} {i m n : Nat} {j : Int}

theorem Linked.copy (h : Linked x j n) (eq : ∀ k>j, y k=x k) : Linked y j n := by
  exact ⟨⟨(eq _ (by omega)).trans h.header.1,(eq _ (by omega)).trans h.header.2.1,
    (eq _ (by omega)).trans h.header.2.2⟩,
    fun k hk hi => (eq _ (by omega)).trans (h.power _ hk hi)⟩

/-- Complement only one raw site, for the diagnostic copy. -/
def invert (x : Row) (j : Int) : Row := fun k => if k=j then !(x k) else x k

theorem invert_right (x : Row) (j : Int) : Rightmost (invert x j) x j :=
  ⟨by simp [invert],fun _ hi => if_neg (by omega)⟩

/-- The control change survives the entire gap between bursts, regardless
of any activity in that gap. The receiver changes between staying on
one destination and switching, at every pair of consecutive receipts. -/
theorem interburst {i n : Nat} (far : threshold n ≤ i) (m : Nat) :
    let j := atSite i
    let w := frame (burst i m) 80
    let a := burst i (m+1)
    let b := frame (invert w j) (2^i-80)
    Linked b j n ∧ a j≠b j ∧ ∀ k, k<n →
      (sent a j k = sent a j (k+1) ↔ sent b j k ≠ sent b j (k+1)) := by
  let j := atSite i
  let w := frame (burst i m) 80
  let a := burst i (m+1)
  let b := frame (invert w j) (2^i-80)
  have lt : 80≤2^i := by
    have := Nat.lt_two_pow_self (n:=i)
    unfold threshold at far
    omega
  have align : frame w (2^i-80)=a := by
    unfold w a burst visit
    rw [← add,← add,show 2^i*m+offset i+(80+(2^i-80))=2^i*(m+1)+offset i by
      rw [Nat.mul_succ];omega]
  have sep : Rightmost b a j := by rw [← align];exact front (invert_right w j) _
  have u : Linked a j n := (repeated (enough far) (m+1)).1
  have v : Linked b j n := u.copy sep.2
  refine ⟨v,Ne.symm sep.1,?_⟩
  intro k hk
  change sent a j k=sent a j (k+1) ↔ ¬sent b j k=sent b j (k+1)
  rw [u.switch hk,v.switch hk]
  exact (show ∀ a b : Bool, b≠a → (a=true ↔ ¬b=true) by decide) _ _ sep.1

private theorem force (x : Row) (j : Int) (t : Nat) (b : Bool) :
    ∃ y, (∀ k, k≠j → y k=x k) ∧ ∀ k≥j, frame y t k=if k=j then b else frame x t k := by
  by_cases ok : frame x t j=b
  · exact ⟨x,fun _ _ => rfl,fun k _ => by split <;> simp_all⟩
  have sep := front (invert_right x j) t
  refine ⟨invert x j,fun _ hi => if_neg hi,?_⟩
  intro k hk
  split
  · next eq =>
      rw [eq]
      exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ sep.1 ok
  next => exact sep.2 k (by omega)

/-- Triangularity loads a desired finite word at any future time by
changing only its own raw cells on the initial row. -/
theorem load (x : Row) (j : Int) (t d : Nat) (y : Row) :
    ∃ p, (∀ k, k<j-↑d ∨ j≤k → p k=x k) ∧
      ∀ k, j-↑d≤k → k<j → frame p t k=y k := by
  induction d with
  | zero => exact ⟨x,fun _ _=>rfl,fun k lo hi=>False.elim (by omega)⟩
  | succ d ih =>
    obtain ⟨w,left,bits⟩ := ih
    let r := j-↑(d+1)
    obtain ⟨p,eq,v⟩ := force w r t (y r)
    refine ⟨p,fun k h => (eq k (by unfold r;omega)).trans (left k (by omega)),?_⟩
    intro k lo hi
    rw [v k lo]
    split
    · next e => rw [e]
    next => exact bits k (by unfold r at *;omega) hi

def patched (p : Row) (i m : Nat) := frame p (visit i m)

/-- Arbitrary data and the selector at a chosen receipt. Every other
visit still runs, on schedule, with its unmodified mode. This is a
choice of initial row, not a write during the computation. -/
theorem program (h : room i n) (m : Nat) (s u v b : Bool) :
    let j := atSite i
    ∃ p, (∀ k, k<j-4 ∨ j≤k → p k=start k) ∧
      (∀ r, Linked (patched p i r) j n ∧ patched p i r j=(!decide (r%2=1))) ∧
      observe (receiver (patched p i m) 0) j=⟨!decide (m%2=1),s,u,v,b⟩ := by
  let j := atSite i
  let z := Bank.mk (!decide (m%2=1)) s u v b
  obtain ⟨p,init,bits⟩ := load start j (visit i m+4485) 4 (set start j z)
  have rep (r : Nat) : Linked (patched p i r) j n ∧ patched p i r j=(!decide (r%2=1)) := by
    have q := same (a:=j) (x:=p) (y:=start) (fun k hk => init k (.inr hk)) (visit i r)
    obtain ⟨a,b⟩ := repeated h r
    exact ⟨a.copy (fun k hk => q k (by omega)),(q j (by omega)).trans b⟩
  refine ⟨p,init,rep,?_⟩
  have zt : observe (set start j z) j=z := set_here _ _ _
  have eq (k : Int) (lo : j-4≤k) (hi : k<j) :
      receiver (patched p i m) 0 k=set start j z k := by
    simp only [receiver,patched,Nat.mul_zero,Nat.zero_add,← add]
    exact bits _ lo hi
  have mode : receiver (patched p i m) 0 j=z.mode := by
    simp only [receiver,Nat.mul_zero,Nat.zero_add]
    exact (rep m).1.lower.2.1.trans (rep m).2
  change observe (receiver (patched p i m) 0) j=z
  rw [← zt,observe,observe,mode,eq _ (by omega) (by omega),eq _ (by omega) (by omega),
    eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  rw [show set start j z j=z.mode from congrArg Bank.mode zt]

end Rule30.Rotor
