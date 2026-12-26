import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkStock

/-!
A bounded block of instruction cells behind a growing prefix of
command 8 returns exactly after a fixed increase in the prefix length.
Each additional cell sees a reversible XOR update with a driver
depending on sixteen earlier cells, so doubling a period suffices.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link

set_option Elab.async false
set_option maxHeartbeats 3500000

def cell (ds : List Op) (n i : Nat) := row n ds (9*n+i)
def drive (ds : List Op) (n i : Nat) :=
  trail head (row n ds) (9*n+i-8)

variable (ds : List Op) {n p : Nat}

theorem cell_step (hn : 2≤n) (i : Nat) :
    cell ds (n+1) i=(cell ds n i ^^ (evolve (drive ds n i <<< 1) 8).testBit 0) := by
  rw [cell,later _ _ (by omega),pull,if_neg (by omega),
    show 9*(n+1)+i-16=9*n+i-8+1 by omega,trail,
    show 9*n+i-8+8=9*n+i by omega,cell,drive,insert,
    Nat.testBit_xor,Nat.testBit_shiftLeft]
  cases row n ds (9*n+i) <;>
    cases (evolve (trail head (row n ds) (9*n+i-8) <<< 1) 8).testBit 0 <;> rfl

theorem drive_bit (hn : 2≤n) (i j : Nat) (hj : j<16) :
    (drive ds n i).testBit j=row (n+1) ds (9*(n+1)+i-1-j) := by
  rw [drive,trailBit _ _ _ _ (by omega),later _ _ (by omega)]
  congr 1
  omega

def Returns (w p : Nat) :=
  ∀(n : Nat),2≤n → ∀i : Nat,i<w → cell ds (n+p) i=cell ds n i

theorem same (hn : 2≤n) {w : Nat} (hp : 67∣p) (h : Returns ds w p)
    (j : Nat) (hj : j<16) :
    (drive ds (n+p) w).testBit j=(drive ds n w).testBit j := by
  rw [drive_bit _ (by omega) _ _ hj,drive_bit _ hn _ _ hj]
  by_cases a : j<w
  · have b := h (n+1) (by omega) (w-1-j) (by omega)
    rw [cell,cell,show n+1+p=n+p+1 by omega,
      show 9*(n+p+1)+(w-1-j)=9*(n+p+1)+w-1-j by omega,
      show 9*(n+1)+(w-1-j)=9*(n+1)+w-1-j by omega] at b
    exact b
  rw [regular _ _ _ (by omega),regular _ _ _ (by omega),stock,stock]
  congr 1
  omega

theorem constant (hn : 2≤n) {w : Nat} (hp : 67∣p) (h : Returns ds w p) (d : Nat) :
    (cell ds (n+d+p) w ^^ cell ds (n+d) w)=(cell ds (n+p) w ^^ cell ds n w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show n+d.succ+p=n+d+p+1 by omega,show n+d.succ=n+d+1 by omega,
      cell_step _ (by omega),cell_step _ (by omega),Loop.shadow (same ds (n:=n+d) (by omega) hp h),←ih]
    exact (show ∀a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide) _ _ _

theorem double {w : Nat} (hp : 67∣p) (h : Returns ds w p) : Returns ds (w+1) (p+p) := by
  intro n hn i hi
  rw [←Nat.add_assoc]
  by_cases a : i<w
  · rw [h _ (by omega) _ a,h n hn _ a]
  have b := constant ds hn hp h p
  rw [show i=w by omega]
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ b

def period : Nat → Nat
  | 0 => 67
  | w+1 => period w+period w

theorem periodBound (w : Nat) : period w=67*2^w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [period,ih,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem returns (w : Nat) : Returns ds w (period w) := by
  induction w with
  | zero => intro n _ i h;omega
  | succ w ih => exact double ds (by rw [periodBound];exact Nat.dvd_mul_right _ _) ih

theorem travel (w d i : Nat) (hi : i<w) :
    cell ds (2+period w*d) i=cell ds 2 i := by
  induction d with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ d ih => rw [Nat.mul_succ,←Nat.add_assoc,returns ds w _ (by omega) _ hi,ih]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
