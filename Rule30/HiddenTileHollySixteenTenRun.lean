import Rule30.HiddenTileHollySixteenTenReturn

/-! The ten-state permutation runs forever on one initial row.
The infinite supply is a limit of finite control blocks. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten
open Routing.Op (LeftEq)

def visits : Nat → Row
  | 0 => fun _ => false
  | n+1 => turn (visits n)

def position (i : State) : Nat → State
  | 0 => i
  | n+1 => arrive (position i n)

def supply : Row := fun j =>
  if j<0 then visits ((-j).toNat/period+1) j else false

theorem stabilized (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤13263*↑n) (b : -j≤13263*↑m) : visits n j=visits m j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [visits,visits]
      apply turnSame l
      intro t p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq supply (turn supply) := by
  intro j l
  rw [supply,if_pos l,visits]
  apply turnSame l
  intro u a b
  rw [supply,if_pos b]
  exact stabilized _ _ _ b (by unfold period;omega) (by unfold period;omega)

variable {i : State} {x : Row}

theorem Present.after (g : Present x supply i) (n : Nat) :
    Present (run x (period*n)) supply (position i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have z : Present (run x (period*n)) (turn supply) (position i n) :=
      ⟨ih.base.trans installed,ih.word⟩
    rw [Nat.mul_succ,run_add,position]
    exact z.returned

theorem Present.contiguous (g : Present x supply i) (n : Nat) (r : Fin 4) :
    run x (13263*n) (9+↑r.val)=(taps (position i n)).testBit r.val :=
  (g.after n).show r

theorem Present.future (g : Present x supply i) (n : Nat) (j : Int) (l : j<0) :
    run x (13263*n) j=supply j := (g.after n).base _ l

theorem distinct (n : Nat) (i k : State) :
    taps (position i n)=taps (position k n) ↔ i=k := by
  rw [unique]
  induction n with
  | zero => rfl
  | succ n ih => rw [position,position,injective,ih]

theorem periodic (i : State) (n : Nat) : position i (n+6)=position i n := by
  induction n with
  | zero => exact (by decide +kernel : ∀k : State,position k 6=k) i
  | succ n ih =>
    rw [show n+1+6=n+6+1 by omega,position,ih,position]

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten
