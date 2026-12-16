import Rule30.WatchHeadCanalMeterThirteenSplitTable

/-! The table admits both new eastern bits on each step. At
tick four the two slot assignments range over all four pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Two (Data)

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem initialCheck (p : Data) :
    2+8*seed p∈frame p 0 ∧ (!(seed p).testBit 11,(seed p).testBit 7)=p := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem forward (p : Data) : ∀i : Fin 21,i.val≠3 → ∀z∈frame p i.val,
    (i.val<20 ∨ edge p=21) → ∀v : Bool,image i.val z v∈frame p (i.val+1) := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem swapped (p q : Data) : ∀z∈frame p 3,∀v : Bool,
    let r := image 3 z v
    ((!r.testBit 10,!r.testBit 8)=p) ∧ wire r q∈frame q 4 ∧
    ∀i : Fin 19,(wire r q).testBit i.val=
      if i.val=8 then !q.2 else if i.val=10 then !q.1 else r.testBit i.val := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem dark (p : Data) : ∀i : Fin (edge p),∀z∈frame p i.val,
    z.testBit 2=true ∨ z.testBit 3=false := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem locks (a : Bool) : ∀z∈frame (a,false) 9,(z >>> 3)%2048∈Canal.safe 7 := by
  cases a <;> decide +kernel

theorem trigger (a : Bool) :
    ∀z∈frame (a,true) (Cycle.date a.toNat),(z >>> 3)%64=12 := by
  cases a <;> decide +kernel

theorem preview (p : Data) :
    ∀z∈frame p 8,(z >>> 3)%64=(if !p.1 && p.2 then 12 else 44) := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

theorem views (p : Data) : ∀i : Fin 11,∀z∈frame p (time i.val),
    display (fun j => z.testBit (j.val+2)) i.val=(current p i.val).tape := by
  rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
