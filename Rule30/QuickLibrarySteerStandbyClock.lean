import Rule30.QuickLibrarySteerStandbyTable

namespace Rule30.Quick.Seven.Library.Steer.Standby
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Construct the west literally by solving the 18-tick
columns from right to left. Its eventual spatial period is 8370. -/

def roll (x : Nat) := ((x%2^18) >>> 1) ||| ((x%2) <<< 17)

theorem rotate (x t : Nat) :
    (roll x).testBit (t%18)=x.testBit ((t+1)%18) := by
  rw [roll,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
  rw [show x%2=x%2^1 by rfl,Nat.testBit_mod_two_pow]
  by_cases l : t%18<17
  · rw [decide_eq_false (by omega : ¬17≤t%18),Bool.false_and,Bool.or_false,
      decide_eq_true (by omega),Bool.true_and,show 1+t%18=(t+1)%18 by omega]
  rw [show t%18=17 by omega,show (t+1)%18=0 by omega]
  simp

def column : Nat → Nat × Nat
  | 0 => (0x35dfd,0)
  | k+1 =>
    let p := column k
    (roll p.1 ^^^ (p.1 ||| p.2),p.1)

def cell (k t : Nat) := (column k).1.testBit (t%18)
def West (x : Row) (t : Nat) := ∀k : Nat,x (-1-↑k)=cell k t

theorem tick {x : Row} {t : Nat} (w : West x t) (safe : (drive t || !x 0)=true) :
    West (Rule30.step x) (t+1) := by
  intro k
  rw [Rule30.step,show -1-↑k-1= -1-↑(k+1:Nat) by omega,w,w,cell,column]
  dsimp only
  rw [Nat.testBit_xor,Nat.testBit_or,rotate]
  have e : ((column k).1.testBit (t%18) || (column k).2.testBit (t%18))=
      (cell k t || x (-1-↑k+1)) := by
    cases k with
    | zero =>
      change (drive t || (0:Nat).testBit (t%18))=(drive t || x 0)
      simp only [Nat.zero_testBit,Bool.or_false]
      cases a : drive t <;> simp [a] at safe ⊢
      exact safe
    | succ k =>
      rw [show -1-↑(k+1:Nat)+1= -1-↑k by omega,w]
      rfl
  rw [e]
  simp [localRule,cell]

theorem west0 (x : Row) (w : West x 18) : West x 0 := w

def block : Nat → Nat × Nat → Nat × Nat
  | 0,p => p
  | k+1,p => block k (roll p.1 ^^^ (p.1 ||| p.2),p.1)

theorem add (n m : Nat) : column (n+m)=block m (column n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [show n+(m+1)=(n+1)+m by omega,ih];rfl

set_option maxHeartbeats 40000000 in
theorem root : column (20+8370)=column 20 := by
  have h0 : column 20=(0xddb0,0x214df) := by
    decide +kernel
  have h1 : column 485=(0x2cb53,0x20d12) := by
    rw [show (485:Nat)=20+465 by decide,add,h0];decide +kernel
  have h2 : column 950=(0x376c,0x38537) := by
    rw [show (950:Nat)=485+465 by decide,add,h1];decide +kernel
  have h3 : column 1415=(0x3b2d4,0x28344) := by
    rw [show (1415:Nat)=950+465 by decide,add,h2];decide +kernel
  have h4 : column 1880=(0xddb,0x3e14d) := by
    rw [show (1880:Nat)=1415+465 by decide,add,h3];decide +kernel
  have h5 : column 2345=(0xecb5,0xa0d1) := by
    rw [show (2345:Nat)=1880+465 by decide,add,h4];decide +kernel
  have h6 : column 2810=(0x30376,0x1f853) := by
    rw [show (2810:Nat)=2345+465 by decide,add,h5];decide +kernel
  have h7 : column 3275=(0x13b2d,0x12834) := by
    rw [show (3275:Nat)=2810+465 by decide,add,h6];decide +kernel
  have h8 : column 3740=(0x2c0dd,0x37e14) := by
    rw [show (3740:Nat)=3275+465 by decide,add,h7];decide +kernel
  have h9 : column 4205=(0x14ecb,0x4a0d) := by
    rw [show (4205:Nat)=3740+465 by decide,add,h8];decide +kernel
  have h10 : column 4670=(0x1b037,0xdf85) := by
    rw [show (4670:Nat)=4205+465 by decide,add,h9];decide +kernel
  have h11 : column 5135=(0x353b2,0x11283) := by
    rw [show (5135:Nat)=4670+465 by decide,add,h10];decide +kernel
  have h12 : column 5600=(0x36c0d,0x137e1) := by
    rw [show (5600:Nat)=5135+465 by decide,add,h11];decide +kernel
  have h13 : column 6065=(0x2d4ec,0x344a0) := by
    rw [show (6065:Nat)=5600+465 by decide,add,h12];decide +kernel
  have h14 : column 6530=(0x1db03,0x14df8) := by
    rw [show (6530:Nat)=6065+465 by decide,add,h13];decide +kernel
  have h15 : column 6995=(0xb53b,0xd128) := by
    rw [show (6995:Nat)=6530+465 by decide,add,h14];decide +kernel
  have h16 : column 7460=(0x376c0,0x537e) := by
    rw [show (7460:Nat)=6995+465 by decide,add,h15];decide +kernel
  have h17 : column 7925=(0x32d4e,0x344a) := by
    rw [show (7925:Nat)=7460+465 by decide,add,h16];decide +kernel
  have h18 : column 8390=(0xddb0,0x214df) := by
    rw [show (8390:Nat)=7925+465 by decide,add,h17];decide +kernel
  exact h18.trans h0.symm

theorem cycle (n : Nat) : column (20+n+8370)=column (20+n) := by
  induction n with
  | zero => exact root
  | succ n ih =>
    rw [show 20+(n+1)+8370=(20+n+8370)+1 by omega,
      show 20+(n+1)=20+n+1 by omega]
    exact congrArg (block 1) ih

theorem periodic {x : Row} {t : Nat} (h : West x t) (i : Int) (l : i≤ -21) :
    x (i-8370)=x i := by
  let k := (-21-i).toNat
  rw [show i-8370= -1-↑(20+k+8370:Nat) by unfold k;omega,
    show i= -1-↑(20+k:Nat) by unfold k;omega,h,h,cell,cell,cycle]

end Rule30.Quick.Seven.Library.Steer.Standby
