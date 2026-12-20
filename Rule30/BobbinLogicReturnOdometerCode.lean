import Rule30.BobbinLogicReturnOdometer

/-! The encoded cursor sequences are all distinct at fixed width and
have exactly the declared period, with identical carries on return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

theorem inject {k a b : Nat} (x : a<5^k) (y : b<5^k) (e : encode k a=encode k b) :
    a=b := by
  induction k generalizing a b with
  | zero => rw [Nat.pow_zero] at x y;omega
  | succ k ih =>
    rw [encode,encode] at e
    have d := (unique _ _).mp (List.append_inj_left e ((size _).trans (size _).symm))
    rw [d] at e
    have u : a%5=b%5 := congrArg Fin.val d
    have m : a/5=b/5 := ih
      ((Nat.div_lt_iff_lt_mul (by decide : 0<5)).mpr (by rwa [←Nat.pow_succ]))
      ((Nat.div_lt_iff_lt_mul (by decide : 0<5)).mpr (by rwa [←Nat.pow_succ]))
      (List.append_cancel_left e)
    omega

theorem cycle (k n : Nat) : encode k (n+5^k)=encode k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [encode,encode,Nat.pow_succ,
        show phase (n+5^k*5)=phase n from Fin.ext (by change (n+5^k*5)%5=n%5;omega),
        show (n+5^k*5)/5=n/5+5^k by omega,ih]

theorem reduce (k n : Nat) : encode k n=encode k (n%5^k) := by
  have e (a m : Nat) : encode k (a+5^k*m)=encode k a := by
    induction m with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,cycle,ih]
  exact (congrArg (encode k) (Nat.mod_add_div n (5^k))).symm.trans (e _ _)

theorem exact (k i j : Nat) : encode k i=encode k j ↔ i%5^k=j%5^k := by
  rw [reduce k i,reduce k j]
  exact ⟨inject (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.mod_lt _ (Nat.pow_pos (by decide))),congrArg _⟩

theorem order (k n : Nat) :
    act (rep unit n) (encode k 0)=encode k 0 ↔ 5^k∣n := by
  rw [(divide k n).1,exact,Nat.zero_mod]
  exact ⟨Nat.dvd_of_mod_eq_zero,Nat.mod_eq_zero_of_dvd⟩

theorem regenerated (k : Nat) :
    Sends (encode k 0) (rep unit (5^k)) (encode k 0) unit := by
  have z := divide k (5^k)
  rw [(exact k (5^k) 0).mpr (by rw [Nat.mod_self,Nat.zero_mod]),
      Nat.div_self (Nat.pow_pos (by decide)),rep,rep,List.append_nil] at z
  exact z

theorem final (k i : Nat) : ∃s : Tape,encode (k+1) i=s++[0] := by
  induction k generalizing i with
  | zero =>
    rw [encode,encode,List.append_nil]
    exact (show ∀d : Digit, row d=(row d).dropLast++[0] by decide) (phase i) |>.symm ▸
      ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨s,e⟩ := ih (i/5)
    rw [encode,e,←List.append_assoc]
    exact ⟨_,rfl⟩

theorem exit (k : Nat) : Scale.exit 0 (encode k 0)=0 := by
  have g (s : Tape) (p : Digit) : Scale.exit p (s++[0])=0 := by
    induction s generalizing p with
    | nil => rfl
    | cons a s ih => rw [List.cons_append,Scale.exit,ih]
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨s,e⟩ := final k 0
    rw [e,g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
