import Rule30.DoubleRelayBobbinUniversalConsole

/-! Reading one binary digit takes an unbounded but finite path.
The search may run with an arbitrary nonzero program counter. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
set_option Elab.async false

theorem lastPair (r : Reader) (b : Bool) (p x y i t : Nat) :
    Leap (.pair r,pack p x y i b.toNat t) (.back r b,pack p x y i 0 t) := by
  have h : pack p x y i 0 t % 3 ≠ 0 := by simp [testS]
  cases b with
  | false =>
    have a : Leap (.pair r,pack p x y i 0 t) (.low r,pack p x y i 0 t) :=
      reject 8 4 (.pair r) rfl (by omega)
    exact a.trans (reject 2 0 (.back r true) rfl h)
  | true =>
    have a : Leap (.pair r,pack p x y i 1 t) (.low r,pack p x y i 1 t) :=
      reject 8 4 (.pair r) rfl (by rw [S];omega)
    exact a.trans (accept 2 0 (.back r false) (pack p x y i 0 t) rfl
      (S _ _ _ _ 0 _) (Nat.one_mul _).symm)

theorem pairs (r : Reader) (b : Bool) (p x y i s t : Nat) :
    Leap (.pair r,pack p x y i (2*s+b.toNat) t)
      (.back r b,pack p x y i 0 (t+s)) := by
  induction s generalizing t with
  | zero => simpa using lastPair r b p x y i t
  | succ s ih =>
    have a : Leap (.pair r,pack p x y i (2*(s+1)+b.toNat) t)
        (.pair r,pack p x y i (2*s+b.toNat) (t+1)) := by
      apply accept 8 4 (.low r) (pack p x y i (2*s+b.toNat) t) rfl
      · rw [show 2*(s+1)+b.toNat=(2*s+b.toNat)+1+1 by omega, S, S]
        omega
      exact T _ _ _ _ _ _
    have u := a.trans (ih (t+1))
    rwa [show t+1+s=t+(s+1) by omega] at u

theorem unpair (r : Reader) (b : Bool) (p x y i s t : Nat) :
    Leap (.back r b,pack p x y i s t) (dispatch r b,pack p x y i (s+t) 0) := by
  induction t generalizing s with
  | zero => exact reject 4 2 (.back r b) rfl (by simp [testT])
  | succ t ih =>
    have a : Leap (.back r b,pack p x y i s (t+1)) (.back r b,pack p x y i (s+1) t) :=
      accept 4 2 (dispatch r b) (pack p x y i s t) rfl (T _ _ _ _ _ _) (S _ _ _ _ _ _)
    have u := a.trans (ih (s+1))
    rwa [show s+1+t=s+(t+1) by omega] at u

theorem readBit (r : Reader) (b : Bool) (p x y i s : Nat) :
    Leap (.pair r,pack p x y i (2*s+b.toNat) 0) (dispatch r b,pack p x y i s 0) := by
  have a := pairs r b p x y i s 0
  rw [Nat.zero_add] at a
  have u := a.trans (unpair r b p x y i 0 s)
  rwa [Nat.zero_add] at u

theorem readZero (r : Reader) (p x y i n t : Nat) :
    Leap (.pair r,pack p x y i (field (n+1) t) 0)
      (dispatch r false,pack p x y i (field n t) 0) :=
  readBit r false p x y i (field n t)

theorem readOne (r : Reader) (p x y i t : Nat) :
    Leap (.pair r,pack p x y i (field 0 t) 0) (dispatch r true,pack p x y i t 0) :=
  readBit r true p x y i t

end Rule30.DoubleRelay.Bobbin.Universal
