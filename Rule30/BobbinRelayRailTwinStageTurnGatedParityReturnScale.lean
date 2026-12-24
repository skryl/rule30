import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnLaunch

/-!
A linear-size load with no zero or parity test in the parameters.
The two stage counts will distinguish the two registers even if absolute time is forgotten.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pre (N i j : Nat) := 7*N+50*(i+j)+189*j
def post (N i j : Nat) := 41*(2*N-i-j)+155*(N-j)
def phase (N i j : Nat) := 23*pre N i j+10+30*post N i j-j
def bias (N : Nat) := 45878*N+634
def depth (N i j : Nat) := Reread.depthAt (pre N i j) (post N i j)
def data (N i j : Nat) (c : Bool) :=
  Reread.tape false true (pre N i j) (post N i j) (phase N i j) (stock c)
def initial (N i j : Nat) (c : Bool) := Double.config (data N i j c) (depth N i j)
def base (N i j : Nat) (c : Bool) := history (data N i j c) (depth N i j) j c
def record (N i j : Nat) (c : Bool) (t : Nat) :=
  WriteChain.Strip.evolve (base N i j c) (billing j c+t)

variable {N i j k m r : Nat} {c : Bool}

theorem balance (u : i≤N) (v : j≤N) :
    155*pre N i j+189*post N i j+634=bias N+i+j ∧ post N i j≤34*pre N i j ∧
    phase N i j+j=23*pre N i j+10+30*post N i j := by
  unfold phase pre post bias
  omega

theorem ready (u : i≤N) (v : j≤N) (c : Bool) :
    Reread.Ready (data N i j c) (depth N i j) (bias N+i) j false (stock c) := by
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

theorem high (N i j : Nat) (c : Bool) : data N i j c 0=true := by
  rw [data,Reread.tape,Double.prepare,Rec.concat,if_pos (by omega),initialBit,
    Reread.source,front,Turn.initial,Stage.seed,Rec.concat,if_pos (by decide)]
  rfl

theorem lifted (u : i≤N) (v : j≤N) (c : Bool) :
    Ascent (initial N i j c) (base N i j c) (billing j c) (frame j c) :=
  ascent (high _ _ _ _) (ready u v c)

theorem orbit (u : i≤N) (v : j≤N) (c : Bool) :
    Active (initial N i j c) (base N i j c) (billing j c) (frame j c) :=
  active (lifted u v c) (aligned j c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
