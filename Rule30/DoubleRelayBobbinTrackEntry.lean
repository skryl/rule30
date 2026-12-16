import Rule30.DoubleRelayBobbinTrackAlphabet

/-! Initial lanes select their midpoint. Reaching a quarter-stride
offset at the end determines the tape length modulo the stride. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {α : Type}

private theorem stop_case (a : Alphabet α) :
    Lane.stop.stride a.B=2^(a.h+2) ∧ Lane.stop.offset a.B=2^(a.h+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,Nat.pow_succ 2 (a.h+1),Nat.mul_comm 2]
  exact ⟨rfl,rfl⟩

private theorem even_case (a : Alphabet α) :
    Lane.even.stride a.B=2^(a.h+2+2) ∧ Lane.even.offset a.B=2^(a.h+2+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+2+2=a.h+1+3 by omega,
    show a.h+2+1=a.h+1+2 by omega,Nat.pow_add 2 (a.h+1) 3,Nat.pow_add 2 (a.h+1) 2]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

private theorem before_case (a : Alphabet α) :
    Lane.before.stride a.B=2^(a.h+3+2) ∧ Lane.before.offset a.B=2^(a.h+3+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+3+2=a.h+1+4 by omega,
    show a.h+3+1=a.h+1+3 by omega,Nat.pow_add 2 (a.h+1) 4,Nat.pow_add 2 (a.h+1) 3]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

theorem entry_case (a : Alphabet α) (c : Controller α) (w : List α) :
    ∃h : Nat,(entry c w).stride a.B=2^(h+2) ∧ (entry c w).offset a.B=2^(h+1) := by
  unfold entry
  cases kind c w with
  | halt => exact ⟨a.h,stop_case a⟩
  | broadcast =>
    cases w.any c.flag
    · exact ⟨a.h+2,even_case a⟩
    exact ⟨a.h+3,before_case a⟩
  | _ => exact ⟨a.h+2,even_case a⟩

theorem entry_live (c : Controller α) (w : List α) :
    live (entry c w)=true ↔ kind c w≠.halt := by
  unfold entry
  cases kind c w <;> cases w.any c.flag <;> decide

theorem finish_mod {h k : Nat}
    (q : (2^(h+1)+2^(h+2)-k%2^(h+2))%2^(h+2)=2^(h+2)/4) : k%2^(h+2)=2^h := by
  have p : 0<2^h := Nat.pow_pos (by decide)
  have t : 2^(h+2)=2^h*4 := by rw [Nat.pow_add]
  have u := Nat.mod_lt k (show 0<2^(h+2) from Nat.pow_pos (by decide))
  rw [t] at u ⊢
  rw [t,Nat.pow_succ 2 h] at q
  by_cases r : k%(2^h*4)≤2^h*2
  · rw [show 2^h*2+2^h*4-k%(2^h*4)=2^h*2-k%(2^h*4)+2^h*4 by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show 2^h*2-k%(2^h*4)<2^h*4 by omega)] at q
    omega
  rw [Nat.mod_eq_of_lt (show 2^h*2+2^h*4-k%(2^h*4)<2^h*4 by omega)] at q
  omega

end Rule30.DoubleRelay.Bobbin.Track
