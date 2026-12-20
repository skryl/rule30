import Rule30.HiddenFollowUnaryPins

/-!
Hold and inversion accumulate parity. In particular the constant
invert stream makes the sampled bit change at every return on one
fixed periodic western background. The initial value remains a
function of the three independently installed source operands.
-/
namespace Rule30.HiddenFollow.Phase.Unary

def toggle (u : Nat → Bool) : Program :=
  fun n => if u n then .invert else .hold

def parity (u : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity u n ^^ u n

theorem xor (u : Nat → Bool) (d : Bool) (n : Nat) :
    eval (toggle u) d n=(d ^^ parity u n) := by
  induction n with
  | zero => simp [eval,parity]
  | succ n ih =>
    rw [eval,ih,parity,toggle]
    cases d <;> cases parity u n <;> cases u n <;> decide

theorem toggles (d : Bool) (n : Nat) :
    eval (fun _ => .invert) d (n+1)=(!eval (fun _ => .invert) d n) := rfl

theorem constant_west (op : Op) (i : Int) (l : i< -2931) (a b c : Bool) :
    load a b c (fun _ => op) (i-84711)=load a b c (fun _ => op) i := by
  have e : index (i-84711)=index i+17 := by unfold index;omega
  have r : offset (i-84711)=offset i := by unfold offset;omega
  rw [load,load,if_pos (by omega),if_pos l,e,r,cell,cell,body,body,Phase.body,Phase.body,
    show (16+32*(index i+17))%34=(16+32*index i)%34 by omega,
    show (16+32*(index i+17)+19)%34=(16+32*index i+19)%34 by omega]

theorem after (u : List Op) (d : Bool) (m : Nat) :
    eval (finite u) d (u.length+m)=eval (finite u) d u.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,eval,ih]
    have g : finite u (u.length+m)=.hold := by
      rw [finite,List.getElem?_eq_none (by omega)]
      rfl
    rw [g]
    rfl

theorem all (f : Bool → Bool) : ∃ a : Op, ∀ d, a.apply d=f d := by
  cases h : f false <;> cases e : f true
  · exact ⟨.zero,by intro d;cases d <;> simp [Op.apply,h,e]⟩
  · exact ⟨.hold,by intro d;cases d <;> simp [Op.apply,h,e]⟩
  · exact ⟨.invert,by intro d;cases d <;> simp [Op.apply,h,e]⟩
  exact ⟨.one,by intro d;cases d <;> simp [Op.apply,h,e]⟩

end Rule30.HiddenFollow.Phase.Unary
