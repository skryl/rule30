import Rule30.QuickStopTripwirePulseNatural

/-! The new lower word leaves the moving source's entire upper
word unchanged. The selector depends on the last two data bits. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Exchange

def seed := 0x30832567de20a432328e
def dataRow := east seed 7
def applied (w : Data) := insert dataRow w
def arrived (w : Data) := east (applied w) 28
def early (w : Data) := !(w.2.1 || w.2.2)
def impose (z : Nat) (b : Bool) := set (set (set z 28 b) 29 (!b)) 30 b
def gateRow (w : Data) (b : Bool) := impose (arrived w) b
def gap (b : Bool) := if b then 1 else 3
def stamp (b : Bool) := if b then 0x5432328e else 0x2432328e
def date (b : Bool) := if b then 792 else 836
def bell (b : Bool) := if b then 846 else 890

set_option maxRecDepth 23000
set_option maxHeartbeats 49000000
set_option Elab.async false

theorem baseCheck :
    seed%2^31=0x2432328e ∧ check 7 seed=true ∧
    dataRow%2^31=0x2432328e ∧ contents dataRow=key := by
  decide +kernel

theorem dataCheck (w : Data) :
    applied w%2^31=0x2432328e ∧ check 28 (applied w)=true ∧
    arrived w%2^31=stamp (early w) ∧ gateRow w (early w)=arrived w := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem gateCheck (w : Data) (b : Bool) :
    gateRow w b%2^31=stamp b ∧ check (gap b) (gateRow w b)=true ∧
    drive (east (gateRow w b) (gap b))=.ten := by
  rcases w with ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> cases b <;> decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Exchange
