import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicInput

/-!
A register band fixes eight low bits and specifies a set of allowed
nine-bit extensions. It imposes no restriction beyond the first
seventeen sites. The packed transition test uses all 65,536 ways
to supply the nine-bit extension and seven fresh eastern sites.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Band where
  low : Nat
  mask : Nat

namespace Band

def Holds (s : Band) (w : Nat) :=
  w%256=s.low ∧ s.mask.testBit ((w>>>8)%512)=true

def fill (s : Band) (i : Nat) := if s.low.testBit i then ones side else 0

def board (s : Band) :=
  join side 8 (bank (fill s) 8) (bank (fun i => striped i 16) 16)

def run (s : Band) (c : Op) : Nat → Nat
  | 0 => join side 9 (bank (constant c) 9) (board s)
  | t+1 => update side (run s c t)

def out (s : Band) (c : Op) (i : Nat) := run s c 8 >>> (side*i)

def test (s : Band) (c : Op) (r : Band) :=
  table (fun i => striped i 16) (fun v => !s.mask.testBit v) 9 0 |||
    (table (out s c) (fun v => decide (v=r.low)) 8 0 &&&
     table (fun i => out s c (i+8)) r.mask.testBit 9 0)

variable {s r : Band} {c : Op} {w j : Nat}

theorem lowBit (h : s.Holds w) (i : Nat) (a : i<8) :
    w.testBit i=s.low.testBit i := by
  rw [←h.1,show 256=2^8 by rfl,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and]

theorem inputBit (h : s.Holds w) (e : j=(w>>>8)%side) (i : Nat) (a : i<24) :
    bit side (board s) i j=w.testBit i := by
  have l := lane e
  by_cases z : i<8
  · rw [board,join_left l z,bankBit _ l _ _ z,lowBit h i z,fill]
    cases q : s.low.testBit i <;> simp [l]
  rw [board,join_right (by omega),bankBit _ l _ _ (by omega),start e _ (by omega),
    Nat.testBit_shiftRight,show 8+(i-8)=i by omega]

theorem launch (c : Op) (h : s.Holds w) (e : j=(w>>>8)%side) (i : Nat) (a : i<33) :
    bit side (run s c 0) i j=(join 1 9 (token c) w).testBit i := by
  have l := lane e
  by_cases z : i<9
  · rw [run,join_left l z,bankBit _ l _ _ z,fixPrefix _ _ _ i z,constant]
    cases q : (token c).testBit i <;> simp [l]
  rw [run,join_right (by omega),inputBit h e _ (by omega),suffix _ _ _ _ (by omega)]

theorem later (c : Op) (h : s.Holds w) (e : j=(w>>>8)%side) (t i : Nat) (a : i+2*t<33) :
    bit side (run s c t) i j=(evolve (join 1 9 (token c) w) t).testBit i := by
  induction t generalizing i with
  | zero => exact launch c h e _ (by omega)
  | succ t ih =>
    have q := update_bit (L:=1) (i:=i) (j:=0) (evolve (join 1 9 (token c) w) t)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [run,update_bit,evolve,q,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem output (c : Op) (h : s.Holds w) (e : j=(w>>>8)%side) (i : Nat) (a : i<17) :
    (out s c i).testBit j=(transfer c w).testBit i := by
  rw [out,Nat.testBit_shiftRight,transfer]
  exact later c h e _ _ (by omega)

theorem drive (ok : s.test c r=ones side) (h : s.Holds w) :
    r.Holds (transfer c w) := by
  have l := lane (w:=w>>>8) rfl
  have t : (s.test c r).testBit ((w>>>8)%side)=true := by
    rw [ok,ones_bit,decide_eq_true l]
  have q (i : Nat) (a : i<9) :
      (out s c (i+8)).testBit ((w>>>8)%side)=((transfer c w)>>>8).testBit i := by
    rw [output c h rfl _ (by omega),Nat.testBit_shiftRight,Nat.add_comm]
  rw [test,Nat.testBit_or,Nat.testBit_and,
    look _ _ l 9 (w>>>8) (fun i a => start rfl i (by omega)),
    look _ _ l 8 (transfer c w) (fun i a => output c h rfl i (by omega)),
    look _ _ l 9 ((transfer c w)>>>8) q,
    show 2^9=512 by rfl,h.2,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  exact t

end Band
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
