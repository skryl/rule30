import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadOutput

/-!
Driving a checkerboard gate and the parity receiver with the same physical pulse train.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The ten-cell western gate is separate from the eastern parity receiver. -/
def seed (i : Nat) :=
  if 122≤i ∧ i≤131 then (0xf1:Nat).testBit (131-i) else strip false i

def cycle (r : Nat) := fillTrace (train pulse [] r) seed

def stock (c : Bool) := Reread.wire c seed
def tape (N i j : Nat) (c : Bool) :=
  Reread.tape false true (pre N i j) (post N i j) (phase N i j) (stock c)
def initial (N i j : Nat) (c : Bool) := Double.config (tape N i j c) (depth N i j)

def site (t : Nat) (q : Nat) : Int := ↑t-908-↑q
def layer (x : Row) (t : Nat) : Tape := fun q => Rule30.run x t (site t q)
def start (r : Nat) := 28+15*r

variable {N i j : Nat} {c : Bool}

theorem ready (u : i≤N) (v : j≤N) (c : Bool) :
    Reread.Ready (tape N i j c) (depth N i j) (bias N+i) j false (stock c) := by
  obtain ⟨h,_,w⟩ := balance u v
  have r : Turn.front false (pre N i j) (post N i j)+phase N i j+
      (3*Turn.speed false+90)=bias N+i := by
    simp only [Turn.front,Turn.speed,Bool.toNat_false]
    omega
  have q : Turn.back true (pre N i j) (post N i j)=phase N i j+j := by
    simp only [Turn.back,Stage.rate,Bool.toNat_true]
    omega
  have p := Reread.prepared false true (pre N i j) (post N i j)
    (phase N i j) (by rw [q];omega) (stock c)
  rw [r,q,Nat.add_sub_cancel_left] at p
  exact p

theorem digit (i : Nat) (g : i<122) : seed i=strip false i := by
  rw [seed,if_neg (by omega)]

theorem paddedSeed : tail seed 132 false := by
  intro i h
  rw [seed,if_neg (by omega)]
  exact outside _ _ _ (by omega)

theorem total (r : Nat) : (train pulse [] r).length=15*r := by
  rw [train_len,show pulse.length=15 from rfl,List.length_nil,Nat.add_zero]

theorem outsideSeed (r : Nat) : tail (cycle r) (132+30*r) (odd r) := by
  have w := far paddedSeed (train pulse [] r)
  rw [total,Head.odd_mul,Bool.false_xor,show 132+2*(15*r)=132+30*r by omega] at w
  exact w

theorem identity (r s : Nat) : cycle (r+s)=fillTrace (train pulse [] r) (cycle s) := by
  rw [cycle,append_train,fill_append]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
