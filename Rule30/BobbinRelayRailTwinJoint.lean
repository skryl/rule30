import Rule30.BobbinRelayRailTwinLiveBoot

/-! Two independent one-cell inputs share one fixed 1861-ray record. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 210000000
set_option maxRecDepth 24000

def bits : Nat := 0x18586bb426b69601de27abb3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3a1120931026a65133e527a8188be15171ff29da588d36d1eecf203d7537830a4b8d40dfd319df8ff5c3e5eedf70efe161aed09afe9628d35fd319df8ff5b882c0292e3b0614971ff29da588d36d1eecf203d7537830a4b8d40dfd319df8ff5c3e501eba9bc18525c7fca7696234d4ca267cbddbee1dfc2c35da135b4b00ef13d5d9e407a8188be1525c760c2930efe15171ff29da58a34d7f4c409afe96234d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df
def plate : Tape := bits.testBit

def head (a b : Bool) : Nat :=
  0xecdb5fff1c76ad ^^^ (a.toNat <<< 38) ^^^ (b.toNat <<< 41)

def dispatch := digits "21202022102"
def tag (b : Bool) := if b then [cold] else [hot,warm,cold]
def rearMark (b : Bool) := dispatch ++ tag b

def lead (a b : Bool) : Trace :=
  if !a then (if !b then digits "02021221202" else digits "01212121222")
  else (if !b then digits "12212121220" else digits "12212002021")

def seed (a b : Bool) (s : Tape) := Rec.concat (head a b).testBit 56
  (Growth.Repeat.unscan dispatch s)

def frame (a b : Bool) (s : Tape) := steps (seed a b s) 11
def stock (s : Tape) := Rec.concat plate 1861 s
def source (a b : Bool) (s : Tape) := seed a b (stock s)
def reference (a b : Bool) (s : Tape) := frame a b (stock s)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Joint
