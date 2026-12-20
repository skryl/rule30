import Rule30.BobbinRelayRailFifteenGrowth

/-! Row-by-row certificate. All bit positions are low ray first. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 20000000

def start : Tape := (0x7422412621 : Nat).testBit

def data : Nat → Strip × Carry
  | 0 => ((0x7422412621,0x38bddbed9de),cold)
  | 1 => ((0x18cefc7fae6,0x27310380518),warm)
  | 2 => ((0x2b710580538,0x148efa7fac4),hot)
  | 3 => ((0x14971a81bc0,0x2b68e57e430),warm)
  | 4 => ((0x2fe96586440,0x10169a79b80),hot)
  | 5 => ((0x101eba9bd80,0x2fe14564200),warm)
  | 6 => ((0x306145e4200,0xf9eba1bd00),hot)
  | 7 => ((0x11a6da3cc00,0x2e5925c3000),warm)
  | 8 => ((0x367926c7000,0x986d938800),hot)
  | 9 => ((0xb8ff958000,0x347006a6000),cold)
  | 10 => ((0x34b00ea8000,0xb4ff150000),hot)
  | 11 => ((0xf503150000,0x30afcea0000),cold)
  | 12 => ((0x30b0d6a0000,0xf4f2940000),hot)
  | 13 => ((0x13532940000,0x2cacd680000),warm)
  | 14 => ((0x3cbdde80000,0x3422100000),hot)
  | 15 => ((0x7422100000,0x38bdde00000),cold)
  | 16 => ((0x18cee600000,0x27311800000),warm)
  | 17 => ((0x2b713800000,0x148ec400000),hot)
  | 18 => ((0x1497c000000,0x2b683000000),warm)
  | 19 => ((0x2fe84000000,0x10178000000),hot)
  | 20 => ((0x10198000000,0x2fe60000000),warm)
  | 21 => ((0x306e0000000,0xf910000000),hot)
  | 22 => ((0x11900000000,0x2e6c0000000),warm)
  | 23 => ((0x36f00000000,0x9000000000),hot)
  | 24 => ((0x9000000000,0x36e00000000),cold)
  | 25 => ((0x3f000000000,0x800000000),hot)
  | 26 => ((0x0,0x3e000000000),cold)
  | 27 => ((0x0,0x38000000000),cold)
  | _ => ((0,0),cold)

theorem checks : ∀ j : Fin 28,
    cellOut (data j.val).1 (data j.val).2 ∧
    (j.val+1<28 → follows (data j.val).1 (data (j.val+1)).1) := by
  decide +kernel

variable {x : Tape} {n k : Nat}

theorem initial (w : Window x (n+2) 42 start) : Covered x n (data 0).1 := by
  have z : ∀ i : Fin 42,fits (cell (data 0).1 (i.val+2)) (start i.val)=true := by
    decide +kernel
  intro i hi
  match i with
  | 0 | 1 => rfl
  | j+2 =>
    rw [show n+(j+2)=n+2+j by omega,w _ (by omega)]
    exact z ⟨j,by omega⟩

theorem row (w : Window x (n+2) 42 start) (l : k<28) :
    Covered (steps x k) n (data k).1 := by
  induction k with
  | zero => exact initial w
  | succ k ih => exact (ih (by omega)).advance ((checks ⟨k,by omega⟩).2 l)

def past : Nat → Trace
  | 0 => []
  | j+1 => (data j).2::past j

theorem backwards (w : Window x (n+2) 42 start) (l : k≤28) :
    trace (steps x k) (n+44) k=past k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [past,trace,steps,(row w (show k<28 by omega)).endBit (checks ⟨k,by omega⟩).1,
      RingScan.recover,ih (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth
