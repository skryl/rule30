import Rule30.TransitBoundary

/-!
A linear-length boundary program suffices if it routes a fixed
positive fraction of all strip states between two prescribed prefixes.
The fraction and the linear constant may depend on those prefixes.
-/
namespace Rule30.Transit.Boundary

open Rule30.Transit

def attach (c : X) : Nat → X → X
  | 0, _ => c
  | n+1, x => cons (x.val 0) (attach c n (tail x))

def push (c : X) (n : Nat) (x : X) := next (attach c n x)

def follow (n : Nat) : List X → X → X
  | [], x => x
  | c::w, x => follow n w (push c n x)

theorem sum_ext (n : Nat) (x : X) {f g : X → Nat} (e : ∀ y, f y = g y) :
    sum x n f = sum x n g := by rw [funext e]

theorem sum_same (n : Nat) (x y : X) {f : X → Nat} (d : Depends n f) :
    sum x n f = sum y n f := by
  induction n generalizing f with
  | zero => exact d _ _ (fun _ hi => by omega)
  | succ n ih =>
    rw [sum,sum,ih (f:=fun z => f (cons false z)) (fun _ _ e => d _ _ (Near.cons false e)),
      ih (f:=fun z => f (cons true z)) (fun _ _ e => d _ _ (Near.cons true e))]

theorem split_sum (n k : Nat) (x : X) (f : X → Nat) :
    sum x (n+k) f = sum x k (fun y => sum y n f) := by
  induction n generalizing f with
  | zero => simp [sum]
  | succ n ih =>
    rw [Nat.succ_add,sum,ih,ih]
    simp only [sum]
    rw [sum_add]

theorem attach_near (c : X) (n : Nat) (x : X) : Near n (attach c n x) x := by
  induction n generalizing x with
  | zero => exact fun _ h => by omega
  | succ n ih => simpa [attach] using Near.cons (x.val 0) (ih (tail x))

theorem sum_attach (c : X) (n : Nat) (f : X → Nat) :
    sum zero n (fun x => f (attach c n x)) = sum c n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum]
    exact congr (congrArg Nat.add (ih (fun x => f (cons false x))))
      (ih (fun x => f (cons true x)))

theorem sum_push (c : X) (n : Nat) (f : X → Nat) :
    sum zero n (fun x => f (push c n x)) = sum (next c) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,← sum_add]
    rw [← ih (fun y => f (cons false y)),← ih (fun y => f (cons true y)),← sum_add]
    apply sum_ext
    intro x
    change f (next (cons false (attach c n x))) + f (next (cons true (attach c n x))) =
      f (cons false (push c n x)) + f (cons true (push c n x))
    rw [next_cons,next_cons]
    cases ((attach c n x).val 0 || (attach c n x).val 1)
    · rfl
    · exact Nat.add_comm _ _

theorem attach_same (c : X) {n : Nat} {x y : X} (e : Near n x y) :
    attach c n x = attach c n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [attach,attach,e _ (by omega),ih (Near.tail e)]

def cross (f : X → Nat) (x y : X) : Nat := if f x = 0 ∧ f y = 1 then 1 else 0

private theorem boundOne {n : Nat} {f : X → Nat} (h : Depends n f) (c : X) :
    sum zero n (fun x => cross f x (push c n x)) ≤ edges n f := by
  let z (x : X) := cross f x (next x)
  have eq (x : X) : cross f x (push c n x) = z (attach c n x) := by
    unfold z cross push
    rw [h _ x (attach_near c n x)]
  rw [sum_ext n zero eq,sum_attach]
  change sum c n z ≤ sum zero (n+2) z
  rw [split_sum]
  have d : Depends 2 (fun y => sum y n z) := by
    intro a b e
    have q : Depends (n+2) z := by
      intro u v k
      unfold z cross
      rw [h u v (Near.mono k (by omega)),h _ _ (Near.next k)]
    clear eq
    have aux (m : Nat) (g : X → Nat) (s : Depends (m+2) g) : sum a m g = sum b m g := by
      induction m generalizing g with
      | zero => exact s _ _ e
      | succ m ih =>
        rw [sum,sum,ih (fun x => g (cons false x)) (fun _ _ k => s _ _ (Near.cons false k)),
          ih (fun x => g (cons true x)) (fun _ _ k => s _ _ (Near.cons true k))]
    exact aux _ _ q
  have p := d _ _ (attach_near zero 2 c)
  change sum (attach zero 2 c) n z = sum c n z at p
  rw [← p]
  change sum (cons (c.val 0) (cons (c.val 1) zero)) n z ≤
    (sum (cons false (cons false zero)) n z + sum (cons false (cons true zero)) n z) +
    (sum (cons true (cons false zero)) n z + sum (cons true (cons true zero)) n z)
  cases c.val 0 <;> cases c.val 1 <;> omega

theorem bound {n : Nat} {f : X → Nat} (h : Depends n f) (b : ∀ x, f x ≤ 1)
    (w : List X) :
    sum zero n (fun x => cross f x (follow n w x)) ≤ w.length * edges n f := by
  induction w with
  | nil =>
    have q : (fun x => cross f x (follow n [] x)) = fun _ => 0 := by
      funext x;simp [cross,follow];omega
    rw [q,List.length_nil,Nat.zero_mul]
    clear h b q
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [sum];omega
  | cons c w ih =>
    have localBound (x : X) : cross f x (follow n (c::w) x) ≤
        cross f x (push c n x) + cross f (push c n x) (follow n w (push c n x)) := by
      have p := b (push c n x)
      rw [follow]
      unfold cross
      split <;> split <;> split <;> omega
    let R := fun x => cross f x (follow n w x)
    have d : Depends n R := by
      intro x y e
      unfold R cross
      rw [h x y e]
      cases w with
      | nil => simp [follow,h x y e]
      | cons k w =>
        rw [follow,follow]
        unfold push
        rw [attach_same k e]
    have g := sum_mono zero n localBound
    rw [sum_add,sum_push c n R,sum_same n (next c) zero d] at g
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans g (Nat.add_le_add (boundOne h c) ih)

open Classical in
noncomputable def connect (r : Nat) (u v : X) (n : Nat) (w : List X) (x : X) :=
  if Near r u x ∧ Near r v (follow n w x) then 1 else 0

/-- The same word must be used on all initial states counted as successes.
Its length may grow linearly with the width of the controlled strip. -/
def Routing : Prop :=
  ∀ (r : Nat) (u v : X), ∃ (C N : Nat), ∀ n, N ≤ n →
    ∃ w : List X, w.length ≤ C*(n+1) ∧ 2^n ≤ C * sum zero n (connect r u v n w)

theorem Routing.expansion (q : Routing) : Expansion := by
  intro r u v
  obtain ⟨C,N,h⟩ := q r u v
  refine ⟨4*C*C,N,?_⟩
  intro n le f d b hu hv
  obtain ⟨w,len,c⟩ := h n le
  have k (x : X) : connect r u v n w x ≤ cross f x (follow n w x) := by
    unfold connect cross
    split
    · rename_i e
      rw [hu _ e.1,hv _ e.2,if_pos (by decide)]
      omega
    · omega
  have p := Nat.le_trans (sum_mono zero n k)
    (Nat.le_trans (bound d b w) (Nat.mul_le_mul_right _ len))
  have t := Nat.mul_le_mul_left 4 (Nat.le_trans c (Nat.mul_le_mul_left C p))
  rw [Nat.pow_add,Nat.mul_comm (2^n)]
  change 4*2^n ≤ _
  apply Nat.le_trans t
  exact Nat.le_of_eq (by ac_rfl)

theorem Routing.transitive (q : Routing) : Transitive := q.expansion.transitive

theorem Routing.physical (q : Routing) : Physical := q.expansion.physical

private theorem one_at (f : X → Nat) (n : Nat) (z x : X)
    (h : ∀ y, Near n z y → f y = 1) : 1 ≤ sum x n f := by
  induction n generalizing f z with
  | zero => exact Nat.le_of_eq (h _ (fun _ q => by omega)).symm
  | succ n ih =>
    have u := ih (fun y => f (cons (z.val 0) y)) (tail z)
      (fun y q => h _ (by simpa only [cons_tail] using Near.cons (z.val 0) q))
    rw [sum]
    cases e : z.val 0 <;> rw [e] at u <;> omega

private theorem agrees (r n t : Nat) (x : X) (h : r+2*t ≤ n) :
    Near r (steps x t) (follow n (List.replicate t zero) x) := by
  induction t generalizing x with
  | zero => exact Near.refl _ _
  | succ t ih =>
    rw [List.replicate_succ,follow,← steps_next]
    refine Near.trans (Near.steps (n:=t) ?_) (ih _ (by omega))
    exact Near.next (Near.mono (Near.symm (attach_near zero n x)) (by omega))

theorem routing_of_transitive (tr : Transitive) : Routing := by
  intro r u v
  obtain ⟨z,t,a,b⟩ := tr r r u v
  let M := r+2*t
  let C := 2^M + t
  refine ⟨C,M,fun n hn => ⟨List.replicate t zero,?_,?_⟩⟩
  · rw [List.length_replicate,Nat.mul_succ]
    unfold C
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  let f := connect r u v n (List.replicate t zero)
  have q (y : X) (e : Near M z y) : f y = 1 := by
    unfold f connect
    exact if_pos ⟨Near.trans a (Near.mono e (by unfold M;omega)),
      Near.trans b (Near.trans (Near.steps e) (agrees _ _ _ _ hn))⟩
  have ge : 2^(n-M) ≤ sum zero n f := by
    have bound := sum_mono zero (n-M) (f:=fun _ => 1) (g:=fun x => sum x M f)
      (fun x => one_at f M z x q)
    rwa [sum_one,← split_sum,Nat.add_sub_of_le hn] at bound
  have p := Nat.mul_le_mul_left (2^M) ge
  rw [← Nat.pow_add,Nat.add_sub_of_le hn] at p
  exact Nat.le_trans p (Nat.mul_le_mul_right _ (Nat.le_add_right _ t))

theorem routing_iff : Routing ↔ Transitive :=
  ⟨Routing.transitive,routing_of_transitive⟩

theorem expansion_iff : Expansion ↔ Transitive :=
  ⟨Expansion.transitive,fun tr => (routing_of_transitive tr).expansion⟩

end Rule30.Transit.Boundary
