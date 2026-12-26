import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopSize

/-!
A transition certificate for sets of eastern prefixes. The initial
word is unrestricted beyond the eight tested cells. Each of 65,536
lanes supplies a full 16-bit input, including the whole light cone
for each of the eight output cells. This allows a command to
restrict the domain of a physical operation later in a cycle.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def constant (c : Op) (i : Nat) := if (token c).testBit i then ones side else 0

def initial (c : Op) :=
  join side 9 (bank (constant c) 9) (bank (fun i => striped i 16) 16)

def batch (c : Op) : Nat → Nat
  | 0 => initial c
  | t+1 => update side (batch c t)

def entry (c : Op) (i : Nat) := batch c 8 >>> (side*i)

variable {j w : Nat}

theorem lane (h : j=w%side) : j<side := by
  rw [h]
  exact Nat.mod_lt _ (by decide)

theorem start (h : j=w%side) (i : Nat) (a : i<16) :
    (striped i 16).testBit j=w.testBit i := by
  rw [stripe _ _ _ a (lane h),h,show side=2^16 from rfl,
    Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and]

theorem first (c : Op) (h : j=w%side) (i : Nat) (a : i<25) :
    bit side (initial c) i j=(join 1 9 (token c) w).testBit i := by
  have l := lane h
  by_cases g : i<9
  · have q := join_left (L:=1) (j:=0) (x:=token c) (y:=w) (by decide) g
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [initial,join_left l g,bankBit _ l _ _ g,q,constant]
    cases e : (token c).testBit i <;> simp [l]
  have q := join_right (L:=1) (j:=0) (x:=token c) (y:=w) (show 9≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at q
  rw [initial,join_right (by omega),bankBit _ l _ _ (by omega),q]
  exact start h _ (by omega)

theorem later (c : Op) (h : j=w%side) (t i : Nat) (a : i+2*t<25) :
    bit side (batch c t) i j=(evolve (join 1 9 (token c) w) t).testBit i := by
  induction t generalizing i with
  | zero => exact first c h _ (by omega)
  | succ t ih =>
    have q := update_bit (L:=1) (i:=i) (j:=0) (evolve (join 1 9 (token c) w) t)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [batch,update_bit,evolve,q,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem output (c : Op) (h : j=w%side) (i : Nat) (a : i<9) :
    (entry c i).testBit j=(transfer c w).testBit i := by
  rw [entry,Nat.testBit_shiftRight,transfer]
  exact later c h _ _ (by omega)

/-- Bit i of a mask means that byte i is allowed. -/
def accepts (mask v : Nat) := mask.testBit (v%256)

def check (c : Op) (source target : Nat) :=
  table (fun i => striped i 16) (fun v => !source.testBit v) 8 0 |||
    table (entry c) target.testBit 8 0

theorem transition {c : Op} {source target : Nat} (e : check c source target=ones side)
    (h : accepts source w=true) : accepts target (transfer c w)=true := by
  have l := lane (w:=w) rfl
  have t : (check c source target).testBit (w%side)=true := by
    rw [e,ones_bit,decide_eq_true l]
  rw [check,Nat.testBit_or,
    look _ _ l 8 w (fun i a => start rfl i (by omega)),
    look _ _ l 8 (transfer c w) (fun i a => output c rfl i (by omega))] at t
  change (!accepts source w || accepts target (transfer c w))=true at t
  rwa [h,Bool.not_true,Bool.false_or] at t

theorem any (w : Nat) : accepts (ones 256) w=true := by
  rw [accepts,ones_bit,decide_eq_true (show w%256<256 by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
