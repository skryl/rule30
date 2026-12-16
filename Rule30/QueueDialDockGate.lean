import Rule30.QueueDialDockRay

/-! A 25-site stationary entrance responds to the complete, untouched
moving trajectory. One pulse travels west, or a permanent lock closes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Tower.Sentry.Canal

def westCode (v : Bits) := 0x1a6117ce74a+2^41*code v
def launch (v : Bits) := if v.a && v.b then 100 else 178
def depart (v : Bits) := launch v+129

variable (v : Bits)

theorem shore : Lower (stage v) (d v) 2 := lower _ _ _

theorem installed : Fast.Top (stage v) (d v+1) (code v) := Tower.Sentry.Canal.upper _ _ _

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

private theorem centered :
    stage v=lay ((d v)-41) 3 (westCode v) := by
  have g : ∀i : Fin 41,(westCode v).testBit i.val=Tower.Sentry.Canal.ground 2 (40-i.val) := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  have e : westCode v >>> 41=code v := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  funext i
  by_cases l : i≤(d v)-41
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=(d v)-41-↑k := ⟨((d v)-41-i).toNat,by omega⟩
    rw [(shore v).west,lower]
  by_cases h : i≤(d v)
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i=(d v)-41+1+↑k := ⟨(i-(d v)+40).toNat,by omega⟩
    rw [Tower.Sentry.Canal.upper,show (d v)-41+1+↑k=(d v)-↑(40-k:Nat) by omega,shore]
    exact (g ⟨k,by omega⟩).symm
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=(d v)+1+↑k := ⟨(i-(d v)-1).toNat,by omega⟩
  rw [installed,show (d v)+1+↑k=(d v)-41+1+↑(41+k:Nat) by omega,Tower.Sentry.Canal.upper,←Nat.testBit_shiftRight,e]

private def oddFront (_t z : Nat) := z.testBit 0

private theorem test : (if v.result then
      inspect oddFront (launch v) 2 (code v) && inspect sends (depart v) 3 (westCode v)
    else inspect sleeps 362 2 (code v))=true := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem sender (q : v.result=true) : First (stage v) (d v) (launch v) := by
  have y := test v
  rw [if_pos q,Bool.and_eq_true] at y
  obtain ⟨h,z,k,e⟩ := inspected y.1 (d v)
  refine ⟨?_,fun t g => (h.1 t g).2⟩
  rw [stage,e,hit,top,(lower _ _ _).current]
  exact ⟨by unfold launch;split <;> decide,k⟩

theorem packet (q : v.result=true) :
    trace (stage v) ((d v)-41) 3 (depart v) ∧
    Tower.Sentry.Canal.Pulse (run (stage v) (depart v)) ((d v)-41) := by
  rw [centered]
  have y := test v
  rw [if_pos q,Bool.and_eq_true] at y
  exact Tower.Sentry.Canal.signal y.2 _

theorem receive (q : v.result=true) :
    First (stage v) 0 (depart v+129*(timer v+10)) := by
  have a := (deliver (packet v q).1 (packet v q).2 (timer v+10)).1
  rw [show d v-41-41*↑(timer v+10:Nat)=0 by unfold d count;omega] at a
  exact a

theorem blocked (q : v.result=false) : Off (stage v) (d v) := by
  have y := test v
  rw [q,if_neg (by decide)] at y
  exact Tower.Sentry.Canal.silent y _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
