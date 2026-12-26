import Rule30.SuccinctWestCubeTransport

/-! Run all sixteen assignments in parallel, clipping the 23 western
rays after each eight-tick step. The 16 sites of the periodic supply
needed for that step move by nine positions at a time. -/
namespace Rule30.Succinct.West.Wave.Cube.Roll
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 95000000

def bundle : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f030cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ffc330ff00c330ff00c330ff00c330ff00c330ff00c330ff00c330ff00c330ff00fff3c0c0cfc3f0f0fff3c0c0cfc3f0f0fff3c0c0cfc3f0f0fff3c0c0cfc3f0f0cfccf3cff0ffcccccfccf3cff0ffcccccfccf3cff0ffcccccfccf3cff0ffcccccfffc0c0c0ccf0f0cfffc0c0c0ccf0f0cfffc0c0c0ccf0f0cfffc0c0c0ccf0f000cc33ff30cf03cc03ff30cc33fc00ff00cc33ff30cf03cc03ff30cc33fc00ff3f033003033f3f3c0f030003333f0f0f3f033003033f3f3c0f030003333f0f0f30cc3ff03fff3fff0fcc30c330ff03cc33ff3cc33ccc3ccc0cff33f033cc00ff66595656596666566a6a6a55655659566959596556666a65656a655669655555
def landed : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cf00ff30cfff00c330ff00c330ff00c330ff00c330ff00c330ff00c330ff00c330ff00c330f0f0fff3c0c0cfc3f0f0fff3c0c0cfc3f0f0fff3c0c0cfc3f0f0fff3c0c0cfc3cccccfccf3cff0ffcccccfccf3cff0ffcccccfccf3cff0ffcccccfccf3cff0fff0f0cfffc0c0c0ccf0f0cfffc0c0c0ccf0f0cfffc0c0c0ccf0f0cfffc0c0c0cc00ff00cc33ff30cf03cc03ff30cc33fc00ff00cc33ff30cf03cc03ff30cc33fc0f0f3f033003033f3f3c0f030003333f0f0f3f033003033f3f3c0f030003333f00ff30cc3ff03fff3fff0fcc30c330ff03cc33ff3cc33ccc3ccc0cff33f033cc555566595656596666566a6a6a55655659566959596556666a65656a65566965

def tail (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => join 256 i (tail k i) (if pattern 4 28 ↑(9*k+i:Nat) then ones 256 else 0)
def clip (x : Nat) := x &&& ones 5888
def tick (x : Nat) := x ^^^ ((x >>> 256) ||| (x >>> 512))
def twice (x : Nat) := tick (tick x)
def four (x : Nat) := twice (twice x)
def turn (k x : Nat) := clip (four (four (join 256 23 x (tail k 16))))
def wind (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => turn i (wind x i)
def rounds (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => match wind x 67 with
    | 0 => rounds 0 i
    | a+1 => rounds (a+1) i

theorem returned : rounds bundle 16=landed := by decide +kernel

theorem reindex : ∀i : Fin 23,∀j : Fin 256,
    bit 256 landed i.val j.val=bit 256 bundle i.val ((j.val+16)%256) := by decide +kernel

end Rule30.Succinct.West.Wave.Cube.Roll
