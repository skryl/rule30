import Rule30.PentaTollEastStrikeGridFifoSerial

/-! Finite control for a decision tree. A depth-n prefix test costs
at most 2n extra register bits. Because only one subtree is active,
the two branches can share a register file. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 700

variable {A B : Type}

def Small.optional (m : Small A) : Small (Option A) where
  width := m.width+1
  encode q i := if h : i.val<m.width then
    match q with
    | some a => m.encode a ⟨i,h⟩
    | none => false
    else q.isSome
  unique := by
    intro x y z
    have u := congrFun z ⟨m.width,by omega⟩
    simp only [Nat.lt_irrefl,dif_neg,not_false_eq_true] at u
    cases x <;> cases y
    · rfl
    · contradiction
    · contradiction
    apply congrArg some
    apply m.unique
    funext i
    have a := congrFun z ⟨i,by omega⟩
    simp only [dif_pos i.isLt] at a
    exact a

def Small.union (m : Small A) (n : Small B) : Small (Sum A B) where
  width := max m.width n.width+1
  encode q i := match q with
    | .inl a => if h : i.val<m.width then m.encode a ⟨i,h⟩ else false
    | .inr a => if h : i.val<n.width then n.encode a ⟨i,h⟩ else true
  unique := by
    intro x y z
    have u := congrFun z ⟨max m.width n.width,by omega⟩
    cases x <;> cases y
    · apply congrArg Sum.inl
      apply m.unique
      funext i
      have a := congrFun z ⟨i,by omega⟩
      simp only [dif_pos i.isLt] at a
      exact a
    · simp [show ¬max m.width n.width<m.width by omega,show ¬max m.width n.width<n.width by omega] at u
    · simp [show ¬max m.width n.width<m.width by omega,show ¬max m.width n.width<n.width by omega] at u
    apply congrArg Sum.inr
    apply n.unique
    funext i
    have a := congrFun z ⟨i,by omega⟩
    simp only [dif_pos i.isLt] at a
    exact a

namespace Dispatch

def fork (l r : Machine) : Machine where
  Q := Option (Sum l.Q r.Q)
  memory := (l.memory.union r.memory).optional
  start := none
  pull q b := match q with
    | none => if b then some (.inr r.start) else some (.inl l.start)
    | some (.inl a) => some (.inl (l.pull a b))
    | some (.inr a) => some (.inr (r.pull a b))
  send q b := match q with
    | none => []
    | some (.inl a) => l.send a b
    | some (.inr a) => r.send a b
  flush q := match q with
    | none => []
    | some (.inl a) => l.flush a
    | some (.inr a) => r.flush a

theorem left (l r : Machine) (w : Word) : (fork l r).step (false::w)=l.step w := by
  suffices h : ∀a,(fork l r).sweep (some (.inl a)) w=l.sweep a w by
    rw [Machine.step,Machine.read]
    exact h l.start
  intro a
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    rw [Machine.read,Machine.read]
    exact congrArg (List.append (l.send a x)) (ih _)

theorem right (l r : Machine) (w : Word) : (fork l r).step (true::w)=r.step w := by
  suffices h : ∀a,(fork l r).sweep (some (.inr a)) w=r.sweep a w by
    rw [Machine.step,Machine.read]
    exact h r.start
  intro a
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    rw [Machine.read,Machine.read]
    exact congrArg (List.append (r.send a x)) (ih _)

theorem cost (l r : Machine) : (fork l r).memory.width=max l.memory.width r.memory.width+2 := rfl

def inspect : Nat → (Word → Machine) → Machine
  | 0,h => h []
  | n+1,h => fork (inspect n (fun w => h (false::w))) (inspect n (fun w => h (true::w)))

theorem select (n : Nat) (h : Word → Machine) (w v : Word) (a : w.length=n) :
    (inspect n h).step (w++v)=(h w).step v := by
  subst n
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [List.length_cons,inspect,List.cons_append,left];exact ih _
    rw [List.length_cons,inspect,List.cons_append,right];exact ih _

theorem width (n m : Nat) (h : Word → Machine) (a : ∀w,(h w).memory.width≤m) :
    (inspect n h).memory.width≤m+2*n := by
  induction n generalizing h with
  | zero => exact a []
  | succ n ih =>
    rw [inspect,cost]
    have l := ih (fun w => h (false::w)) (fun _ => a _)
    have r := ih (fun w => h (true::w)) (fun _ => a _)
    omega

def digits : Nat → Nat → Word
  | 0,_ => []
  | n+1,k => decide (k%2=1)::digits n (k/2)

def number : Word → Nat
  | [] => 0
  | b::w => b.toNat+2*number w

theorem size (n k : Nat) : (digits n k).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem code (n k : Nat) (h : k<2^n) : number (digits n k)=k := by
  induction n generalizing k with
  | zero => simp at h;rw [h];rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [digits,number,ih _ (by omega)]
    by_cases a : k%2=1
    · rw [decide_eq_true a];change 1+_=k;omega
    rw [decide_eq_false a];change 0+_=k;omega

end Dispatch
end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial
