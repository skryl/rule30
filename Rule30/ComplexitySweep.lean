import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowBoard

/-!
Scan a branching program with a single countdown. No permutations or
injectivity are required. Each vertex tests at most one input bit.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}

structure Branch (α : Type) (n : Nat) where
  key : α
  low : Fin n
  high : Fin n

abbrev Layer (α : Type) (n : Nat) := Fin n → Branch α n

variable (v : α → Bool)

def target (a : Branch α n) := if v a.key then a.high else a.low

structure Slot (α : Type) (n : Nat) extends Branch α n where
  after : Fin n

def layer (w : List (Branch α n)) : List (Slot α n) :=
  match w with
  | [] => []
  | a::w => ⟨a,⟨min w.length (n-1), by have := a.low.isLt;omega⟩⟩::layer w

def count (a : Slot α n) (i : Nat) :=
  if i=0 then a.after.val+(target v a.toBranch).val else i-1

theorem bound (a : Slot α n) (i : Nat) (h : i<2*n) :
    count v a i<2*n := by
  have := (target v a.toBranch).isLt
  have := a.after.isLt
  unfold count
  split <;> omega

def walk : List (Slot α n) → Nat → Nat
  | [],i => i
  | a::w,i => walk w (count v a i)

theorem pass (w : List (Slot α n)) (i : Nat) (h : w.length≤i) :
    walk v w i=i-w.length := by
  induction w generalizing i with
  | nil => simp [walk]
  | cons a w ih =>
    rw [List.length_cons] at h
    rw [walk,count,if_neg (by omega),ih _ (by omega),List.length_cons]
    omega

theorem depth (w : List (Branch α n)) : (layer w).length=w.length := by
  induction w <;> simp_all [layer]

theorem fire (w : List (Branch α n)) (i : Nat) (h : i<w.length) (e : w.length≤n) :
    walk v (layer w) i=(target v w[i]).val := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    rw [List.length_cons] at e
    cases i with
    | zero =>
      simp only [layer,walk,count,if_true,List.getElem_cons_zero,Nat.min_eq_left (show w.length≤n-1 by omega)]
      rw [pass _ _ _ (by rw [depth];omega),depth]
      omega
    | succ i =>
      rw [layer,walk,count,if_neg (by omega),Nat.add_sub_cancel,ih _ (by simpa using h) (by omega),
        List.getElem_cons_succ]

def evaluate : List (Layer α n) → Fin n → Fin n
  | [],i => i
  | l::w,i => evaluate w (target v (l i))

def order (w : List (Layer α n)) := w.flatMap fun l => layer (List.ofFn l)

theorem append (u w : List (Slot α n)) (i : Nat) :
    walk v (u++w) i=walk v w (walk v u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih => exact ih (count v a i)

theorem one (l : Layer α n) (i : Fin n) :
    walk v (layer (List.ofFn l)) i.val=(target v (l i)).val := by
  rw [fire _ _ _ (by simp) (by simp)]
  simp

theorem correct (w : List (Layer α n)) (i : Fin n) :
    walk v (order w) i.val=(evaluate v w i).val := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    change walk v (layer (List.ofFn l)++order w) i.val=_
    rw [append,one]
    exact ih _

theorem size (w : List (Layer α n)) : (order w).length=w.length*n := by
  induction w with
  | nil => simp [order]
  | cons l w ih =>
    change (layer (List.ofFn l)++order w).length=_
    rw [List.length_append,depth,List.length_ofFn,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Rule30.Complexity.Sweep
