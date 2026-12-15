import Rule30.WatchHeadCanalMeterTable

/-! Each row leaves an arbitrary eastern continuation. The
clock at site −26 is read at every tick of both transfers. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter

def duration (d : Nat) := if d<2 then 19 else if d=2 then 54 else 7
def shift (d : Nat) := if d<2 then 0 else 6
def onset (d : Nat) := if d<2 then 0 else 19
def writeTag (b : Bool) := b.toNat
def readTag (b : Bool) := 2+b.toNat

set_option maxRecDepth 9000
set_option maxHeartbeats 17000000
set_option Elab.async false

theorem shiftCheck : ∀d : Fin 4,∀t : Fin (duration d.val),
    (stage d.val t.val).valid (stage d.val (t.val+1)) (shift d.val+t.val)=true := by
  decide +kernel

theorem clockCheck : ∀d : Fin 4,∀t : Fin (duration d.val+1),
    14<(stage d.val t.val).width ∧ ∀ v∈(stage d.val t.val).free,
      ((stage d.val t.val).val v).testBit 14=
      if d.val=2 ∧ t.val=54 then false else beat (onset d.val+t.val) := by
  decide +kernel

theorem writeCheck (b : Bool) :
    39≤(stage (writeTag b) 19).width ∧ ∀v∈(stage (writeTag b) 19).free,
      (stage (writeTag b) 19).val v%2^39=storage b := by
  cases b <;> decide +kernel

theorem readCheck (b : Bool) :
    33<(stage (readTag b) 7).width ∧ ∀v∈(stage (readTag b) 7).free,
      let z := (stage (readTag b) 7).val v
      z.testBit 27=true ∧ z.testBit 28=false ∧ z.testBit 33=b := by
  cases b <;> decide +kernel

theorem drops :
    27<(stage 2 26).width ∧ ∀v∈(stage 2 26).free,
      ((stage 2 26).val v).testBit 27=false := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
