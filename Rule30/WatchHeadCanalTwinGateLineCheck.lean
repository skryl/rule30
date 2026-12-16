import Rule30.WatchHeadCanalTwinGateLine

/-! All positive paths end in the standard packet. Every arrested path
after an intervention enters the closed eleven-bit silence set. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Meter.Thirteen.Two (Data)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

def prior (p : Data) (a : Mode) := (Cascade.scan 5 (ready p) (delay a)).getD 0
def switched (p : Data) (a : Mode) :=
  if a.isSome then prior p a ^^^ 2^(offset a) else prior p a
def finish (p : Data) (a : Mode) :=
  Cascade.scan (5+delay a) (switched p a) (boundary p a-delay a)
def finalWord (p : Data) (a : Mode) := (finish p a).getD 0

theorem measured (p : Data) (a : Mode) :
    Cascade.scan 5 (ready p) (delay a)=some (prior p a) := by
  rcases p with ⟨u,v⟩
  cases a with
  | none => rfl
  | some q => cases u <;> cases v <;> cases q <;> decide +kernel

theorem marks (p : Data) (q : Probe) :
    (prior p (some q)).testBit (offset (some q))=label p q := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> cases q <;> decide +kernel

theorem checked (p : Data) (a : Mode) (e : sends p a=true ∨ a.isSome=true) :
    finish p a=some (finalWord p a) ∧
    (sends p a=true → Packet.agree 16 (finalWord p a) 0xadb=true) ∧
    (sends p a=false → (finalWord p a)%2048∈Canal.safe 7) := by
  rcases p with ⟨u,v⟩
  revert e
  cases a with
  | none => cases u <;> cases v <;> decide +kernel
  | some q => cases u <;> cases v <;> cases q <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
