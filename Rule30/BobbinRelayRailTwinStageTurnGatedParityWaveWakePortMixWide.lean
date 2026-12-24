import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixLow

/-!
The width-nine block contracts to sixteen local states after three symbols.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Four successive Rule 30 ticks when the input block is
a, !a, a, a and the NOR lane is 0, !a, a, !a. -/
def sweep (v : Nine) (a : Bool) : Nine :=
  advance (advance (advance (advance v a false) (!a) (!a)) a a) a (!a)

def middle (v : Nine) (a : Bool) : Nine :=
  advance (advance v a false) (!a) (!a)

def thin (v : Nine) :=
  v.c && (v.e == (!v.d)) && (v.f == ((!v.d) || v.i)) && v.g && (v.h == (v.d ^^ v.i))

def small (d i j k : Bool) : Nine :=
  ⟨true,d,!d,(!d) || i,true,d ^^ i,i,j,k⟩

/-- The nine sites after two more input blocks, following a high. -/
def core (a b : Bool) : Nine := ⟨true,!b,b,b,true,true,b,false,a⟩

theorem unpack (v : Nine) (h : thin v=true) : v=small v.d v.i v.j v.k := by
  obtain ⟨c,d,e,f,g,h',i,j,k⟩ := v
  simp [thin] at h
  rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

theorem tighten (v : Nine) (a b z : Bool) :
    thin (sweep (sweep (sweep v a) b) z)=true := by
  have w : ∀c d e f g h i a b z : Bool,
      thin (sweep (sweep (sweep ⟨c,d,e,f,g,h,i,false,false⟩ a) b) z)=true := by
    decide +kernel
  exact w v.c v.d v.e v.f v.g v.h v.i a b z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
