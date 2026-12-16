import Rule30.DoubleRelayBobbinWeaveArrayDefs

/-! Scan through the actual finite list. The bit emitted at each
element is the complement of the inclusive prefix parity. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index

variable {α β : Type}

def relay (a : α → Bool) (b : Bool → α → β) (q : Bool) : List α → Bool × List β
  | [] => (q,[])
  | z::u =>
    let p := q ^^ a z
    let v := relay a b p u
    (v.1,b p z::v.2)

theorem relay_last (a : α → Bool) (b : Bool → α → β) (q : Bool) (u : List α) (z : α) :
    relay a b q (u++[z])=
      let v := relay a b q u
      (v.1 ^^ a z,v.2++[b (v.1 ^^ a z) z]) := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append,relay,ih]

theorem relay_count (a : α → Bool) (b : Bool → α → β) (q : Bool) (u : List α) :
    (relay a b q u).1=u.foldl (fun p z => p ^^ a z) q := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => exact ih _

theorem relay_marks (n d : Nat) (x : Nat → α) (a : α → Bool) (b : Bool → α → β)
    (h : ∀i<n+1,a (x i)=active d i) :
    relay a b false (array (n+1) x)=
      (!n.testBit d,array (n+1) (fun i => b (!i.testBit d) (x i))) := by
  induction n with
  | zero =>
    rw [array_succ,array_succ,array_zero,array_zero,List.nil_append,List.nil_append]
    simp [relay,h _ (by omega : 0<0+1),active_head]
  | succ n ih =>
    have g : (!n.testBit d ^^ a (x (n+1))) = !(n+1).testBit d := by
      rw [h (n+1) (by omega),toggle]
      cases n.testBit d <;> cases active d (n+1) <;> rfl
    rw [array_succ,relay_last,ih (fun i l => h i (by omega))]
    simp only [g]
    rw [array_succ (n+1)]

theorem relay_power (n d : Nat) (x : Nat → α) (a : α → Bool) (b : Bool → α → β)
    (h : ∀i<2^n,a (x i)=active d i) (l : d<n) :
    relay a b false (array (2^n) x)=
      (false,array (2^n) (fun i => b (!i.testBit d) (x i))) := by
  have p : 2^n-1+1=2^n := Nat.sub_add_cancel (Nat.two_pow_pos n)
  have e := relay_marks (2^n-1) d x a b (by rw [p];exact h)
  rw [p,Nat.testBit_two_pow_sub_one,decide_eq_true l] at e
  exact e

def xorCount (a : α → Bool) (u : List α) := u.foldl (fun p z => p ^^ a z) false

theorem single_count (n m : Nat) (x : Nat → α) (a : α → Bool) (b : Bool)
    (h : ∀i<n,a (x i)=(decide (i=m) && b)) :
    xorCount a (array n x)=(decide (m<n) && b) ∧
    (array n x).any a=(decide (m<n) && b) ∧
    ((array n x).filter a).length=(decide (m<n) && b).toNat := by
  induction n with
  | zero => simp [xorCount]
  | succ n ih =>
    obtain ⟨p,q,r⟩ := ih (fun i l => h i (by omega))
    rw [array_succ,xorCount,List.foldl_append,←xorCount,List.foldl_cons,List.foldl_nil,
        List.any_append,List.filter_append,List.length_append,p,q,r]
    by_cases e : m<n
    · simp [e,h n (by omega),show n≠m by omega,show m<n+1 by omega]
    by_cases f : m=n
    · subst m;cases b <;> simp [h n (by omega)]
    simp [e,f,Ne.symm f,h n (by omega),show ¬m<n+1 by omega]

end Rule30.DoubleRelay.Bobbin.Weave.Index
