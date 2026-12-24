import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortReadout

/-!
The four physical launches and a strip extending through offset twelve.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The nine cells at offsets 4 through 12 from a tap. -/
structure Nine where
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  j : Bool
  k : Bool
  deriving DecidableEq

def advance (v : Nine) (a b : Bool) : Nine :=
  ⟨a ^^ (b || v.c), b ^^ (v.c || v.d), v.c ^^ (v.d || v.e),
    v.d ^^ (v.e || v.f), v.e ^^ (v.f || v.g), v.f ^^ (v.g || v.h),
    v.g ^^ (v.h || v.i), v.h ^^ (v.i || v.j), v.i ^^ (v.j || v.k)⟩

/-- A and B are the physical NOR at +2,+3. -/
structure Arm where
  a : Tape
  b : Tape
  rest : Nat → Nine

def Runs (x : Arm) :=
  Nor.Reset x.a x.b 0 ∧ ∀t,x.rest (t+1)=advance (x.rest t) (x.a t) (x.b t)

abbrev Four := Bool → Bool → Arm

/-- Changing the first argument advances the source stream by four
ticks. Changing the second argument complements the source stream.
Only the specified physical update laws constrain the other ten cells. -/
def Sources (X : Four) (p : Nat) :=
  (∀u v,Runs (X u v)) ∧
  (∀u v,Nor.Anti (X u v).a 0 p) ∧
  (∀u v t,(X u v).a t=((X false false).a (t+(if u then 4 else 0)) ^^ v))

def low (x : Arm) : Tape := fun t => (x.rest t).f
def high (x : Arm) : Tape := fun t => (x.rest t).k

def Linear (X : Four) (pin : Arm → Tape) (s : Nat) :=
  ∀t≥s,(pin (X false false) t ^^ pin (X false true) t)=
       (pin (X true false) t ^^ pin (X true true) t)

theorem slab {x : Arm} (r : Runs x) :
    Nor.Block x.a x.b (fun t => (x.rest t).c) (fun t => (x.rest t).d)
      (fun t => (x.rest t).e) (low x) 0 :=
  ⟨fun t _ => congrArg Nine.c (r.2 t),fun t _ => congrArg Nine.d (r.2 t),
    fun t _ => congrArg Nine.e (r.2 t),fun t _ => congrArg Nine.f (r.2 t)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
