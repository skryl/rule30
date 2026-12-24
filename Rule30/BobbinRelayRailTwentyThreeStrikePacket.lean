import Rule30.BobbinRelayRailTwentyThreeStrikeInverse

/-! The converter supplies an alternating input to a 963-ray packet. Four rows with the first two possible control digits suffice to observe every one-tick action on the first three operands. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def init (a b : Bool) :=
  (base >>> 85) ||| (tile a <<< 214) ||| (tile b <<< 586) ||| (tile false <<< 958)

def port (u : Nat) (i : Nat) := u.testBit (218+372*i)
def request (u : Nat) (i : Nat) := u.testBit (217+372*i) || u.testBit (216+372*i)

def next (odd : Bool) (w : Nat) :=
  Repeat.nextBits (if odd then Carry.warm else Carry.hot) w % 2^963

structure Bank where
  aa : Nat
  ab : Nat
  ba : Nat
  bb : Nat

def startBank : Bank := ⟨init false false,init false true,init true false,init true true⟩
def advance (odd : Bool) (s : Bank) : Bank :=
  ⟨next odd s.aa,next odd s.ab,next odd s.ba,next odd s.bb⟩

def choose (s : Bank) (x y : Bool) :=
  if port s.aa 0 == x then
    if port s.aa 1 == y then s.aa else s.ab
  else
    if port s.ba 1 == y then s.ba else s.bb

def encode (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) :=
  p.toNat+2*(q false).toNat+4*(q true).toNat+8*(r false false).toNat+
    16*(r false true).toNat+32*(r true false).toNat+64*(r true true).toNat

def action (s : Bank) : Nat :=
  encode (request s.aa 0) (fun x => request (choose s x false) 1)
    (fun x y => request (choose s x y) 2)

def record : Nat → Bool → Bank → Nat
  | 0,_,_ => 0
  | n+1,b,s => (1 <<< action s) ||| record n (!b) (advance b s)

def unit (a b : Bool) : Data :=
  fun i => if i=0 then a else if i=1 then b else false

def packet (a b : Bool) : Nat → Nat
  | 0 => init a b
  | t+1 => next (t%2==1) (packet a b t)

def table (t : Nat) : Bank :=
  ⟨packet false false t,packet false true t,packet true false t,packet true true t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
