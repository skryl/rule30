import Rule30.HiddenTileSprucePlate

/-! All ticks of the finite detector prefix. A single optional
flip is applied before checking its tick and propagating onward. -/
namespace Rule30.HiddenTile.Spruce.Plate

def sample (d j t p : Nat) := if t=d then p ^^^ 2^j else p

def scan (v : Bool) (d j : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,p =>
    let q := sample d j t p
    decide ((q>>>(10934-t))%2^19=tag ↔ v=true ∧ t=6255) &&
      scan v d j n (t+1) (tick q)

set_option exponentiation.threshold 24000
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000

theorem ordinary (b : Bool) : scan b 9800 0 9800 0 (full b)=true := by
  cases b <;> decide +kernel

theorem edit1 : scan false 6 12066 9800 0 (full true)=true := by decide +kernel
theorem edit2 : scan false 790 12059 9800 0 (full true)=true := by decide +kernel
theorem edit3 : scan false 6157 4694 9800 0 (full true)=true := by decide +kernel
theorem edit4 : scan false 6255 4689 9800 0 (full true)=true := by decide +kernel

end Rule30.HiddenTile.Spruce.Plate
