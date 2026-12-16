import Rule30.WatchHeadCanalMeterThirteenTable

/-! The quiet lap needs no assumption about future input.
For synchronization only the already observed quiet ticks count. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

def prune (s : Stage) (t : Nat) :=
  {s with free:=s.free.filter (fun v => clock t || !(s.val v).testBit 0)}

set_option maxRecDepth 5600
set_option maxHeartbeats 26000000
set_option Elab.async false

theorem safeLap : ∀i : Fin 13,
    (sector 0 i.val).valid (sector 0 (i.val+1)) (11+i.val)=true := by
  decide +kernel

theorem warm : ∀i : Fin 14,
    (prune (sector 1 i.val) (10+i.val)).valid (sector 1 (i.val+1)) (10+i.val)=true := by
  decide +kernel

theorem landed (d : Nat) (h : d=0 ∨ d=1) :
    let s := sector d (13+d)
    5≤s.width ∧ ∀v∈s.free,
      (s.val v).testBit 0=true ∨ s.val v%32∈[14,22,30] := by
  rcases h with rfl|rfl <;> decide +kernel

theorem prime : ∀z∈[14,22,30],∀b : Bool,
    z+32*b.toNat∈(sector 0 0).free := by decide +kernel

theorem passes : ∀i : Fin 7,
    (sector 2 i.val).valid (sector 2 (i.val+1)) (12+i.val)=true := by
  decide +kernel

theorem writing : ∀i : Fin 8,
    let s := sector 2 i.val
    39≤s.width ∧ ∀v∈s.free,
      (s.val v).testBit 29=beat 11 i.val ∧ (s.val v).testBit 14=beat 26 i.val ∧
      (i.val=7 → s.val v%2^39=storage false) := by
  decide +kernel

theorem reading (b : Bool) :
    let s := stage (readTag b) 6
    34<s.width ∧ ∀v∈s.free,
      (s.val v).testBit 29=true ∧ (s.val v).testBit 33=false ∧ (s.val v).testBit 34=b := by
  cases b <;> decide +kernel

theorem present : ∀i : Fin 14,
    let s := stage 2 i.val
    29<s.width ∧ ∀v∈s.free,
      (s.val v).testBit 29=(if i.val=13 then false else beat 11 (7+i.val)) := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
