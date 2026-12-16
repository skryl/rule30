import Rule30.WatchHeadCanalTwinGateTable

/-! Check every edge and every command, including each free upper
bit, in the Lean kernel. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Meter.Thirteen
open Two (Data)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def top (k : Nat) : Nat := match k with
  | 0 => 26
  | 1 => 25
  | 2 => 23
  | 3 => 22
  | 4 | 5 => 20
  | 6 => 17
  | 7 => 10
  | _ => 6
def count (p : Data) := if p.2 then Split.stop p.1+1 else 9
def cell (z : Nat) : Row := fun i => z.testBit (i+40).toNat
def tone (p : Data) (t : Nat) := if t=date p.1 then true else ground (4+t) 3

theorem initial (p : Data) :
    let d := atTick p 0
    d.width=67 ∧ ∃v∈d.free, d.val v=Plan.Packed.join 1 41 0x189c989cf08 (code p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem edges (p : Data) :
    ∀t : Fin (limit p), (atTick p t.val).valid (atTick p (t.val+1)) (5+t.val)=true := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem samples (p : Data) :
    ∀t : Fin (limit p+1), let d := atTick p t.val
    41<d.width ∧ ∀v∈d.free, let z := d.val v
    z.testBit 37=tone p t.val ∧
      (t.val<contact p.1 → (z.testBit 40=true ∨ z.testBit 41=false)) ∧
      (t.val=contact p.1 → z.testBit 40=false ∧ z.testBit 41=true) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem quietCheck (a : Bool) :
    let d := atTick (a,false) 41
    52≤d.width ∧ ∀v∈d.free, (d.val v >>> 41)%2048∈Canal.safe 6 := by
  cases a <;> decide +kernel

theorem displayCheck (p : Data) :
    ∀k : Fin (count p), let d := atTick p (time k.val)
    time k.val≤limit p ∧ 40+top k.val<d.width ∧
      ∀v∈d.free, view (cell (d.val v)) k.val=(Split.current p k.val).tape := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
