import Rule30.DoubleRelayBobbinTrackHeddleHarvest
import Rule30.DoubleRelayBobbinTrackHeddleHarvestSource

/-! Two independent one-site inputs, a fixed western source and
an open eastern tail. All four bits of the literal starting word
are present in chronological order before the generated sweeps. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

def payload (a b : Bool) : Nat :=
  0x18ee5420063a8d2cefa421e5530aeb0112d35c99407 |||
    ((!a).toNat <<< 9) ||| ((!b).toNat <<< 21)

def board (east : Row) (a b : Bool) := Settle.patch 170 (payload a b) east

variable (east : Row) (a b : Bool)

theorem held : Hold.Safe (board east a b) true := by
  apply Hold.high (Settle.launched ..).1
  all_goals cases a <;> cases b <;> rfl

theorem pins :
    board east a b 11= !a ∧ board east a b 23= !b := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

private theorem off (b : Bool) (k n : Nat) (h : n≠k) :
    (b.toNat <<< k).testBit n=false := by
  rw [Nat.testBit_shiftLeft]
  by_cases l : n<k
  · simp [show ¬n≥k by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show b.toNat<2^1 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (show 1≤n-k by omega)))]
  simp

theorem independent (c d : Bool) (i : Int)
    (p : i=11 → a=c) (q : i=23 → b=d) :
    board east a b i=board east c d i := by
  by_cases x : i=11
  · rw [x,(pins ..).1,(pins ..).1,p x]
  by_cases y : i=23
  · rw [y,(pins ..).2,(pins ..).2,q y]
  simp only [board,Settle.patch,install,payload,Nat.testBit_or,
    off _ _ _ (show (i-2).toNat≠9 by omega),
    off _ _ _ (show (i-2).toNat≠21 by omega)]

theorem input :
    let x := board east a b
    [run x 1 12, run x 2 12, run x 3 24, run x 4 25]=(start a b).tape := by
  dsimp only
  have p : Has (board east a b) 2 170 (payload a b) := (Settle.launched ..).2
  have eq (t : Nat) (l : t≤4) := p.after (m:=20) t (by omega)
  have h1 : run (board east a b) 1 12=_ := (eq 1 (by decide) 9 (by decide)).symm
  have h2 : run (board east a b) 2 12=_ := (eq 2 (by decide) 8 (by decide)).symm
  have h3 : run (board east a b) 3 24=_ := (eq 3 (by decide) 19 (by decide)).symm
  have h4 : run (board east a b) 4 25=_ := (eq 4 (by decide) 19 (by decide)).symm
  rw [h1,h2,h3,h4]
  cases a <;> cases b <;> decide +kernel

def bit (z : Nat) := !(z.testBit 3 || z.testBit 4)

theorem sample {x : Row} {w z : Nat} (h : Hold.Safe x true)
    (p : Has x 2 w z) (n : Nat) (l : 5+11*n≤w) :
    run x (11*n+1) 5=bit (Settle.rounds z n) := by
  have g := Settle.throughRounds h.1 p n 5 l
  have r : run x (11*n) 5=_ := (g 3 (by decide)).symm
  have s : run x (11*n) 6=_ := (g 4 (by decide)).symm
  apply Bool.eq_iff_iff.mpr
  rw [run_add,Pace.port (h.cycle n),Pace.quiet,r,s,bit]
  simp

theorem contact {x : Row} (h : Hold.Safe x true) (n : Nat) :
    Pace.signal x (11*n+3) ↔ run x (11*n+1) 5=true := by
  rw [Pace.report h,show (11*n+3)/11=n by omega,
    show (11*n+3)%11=3 by omega,Pace.contact,run_add,Pace.port (h.cycle n)]
  simp

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
