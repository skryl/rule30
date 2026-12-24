import Rule30.CouplerStripeWeftLatch

/-! The first instruction clears the accumulator and combines
both inputs in the latch. Each later data bit keeps or inverts that
result. The last value travels into the release test. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def keep (v : Word) : Program := v.map (fun d => (d,d))
def route (v : Word) : Program := (true,true)::keep v

def memory (v : Word) (b : Bool) := v.foldl (fun a d => a ^^ d) b

theorem retain (v : Word) (b : Bool) :
    trace (keep v) (false,b)=(false,memory v b) := by
  induction v generalizing b with
  | nil => rfl
  | cons d v ih =>
    have e : tick (d,d) (false,b)=(false,b ^^ d) := by cases b <;> cases d <;> rfl
    change trace ((d,d)::keep v) (false,b)=_
    rw [trace,e,ih]
    rfl

theorem routed (v : Word) (z : Bits) :
    trace (route v) z=(false,memory v (!(z.1 || z.2))) := by
  have e : tick (true,true) z=(false,!(z.1 || z.2)) := by
    cases z with | mk a b => cases a <;> cases b <;> rfl
  rw [route,trace,e,retain]

theorem condition (old c : Bool) :
    (!((joined old c).1 || (joined old c).2))=(!old && c) := by
  cases old <;> cases c <;> rfl

theorem routed_time (v : Word) : 1+2*(route v).length=3+2*v.length := by
  simp only [route,keep,List.length_cons,List.length_map];omega

variable {x : Row} {v : Word} {m d : Nat} {z : Bits} {old : Bool}

theorem Loaded.control (h : Loaded x ⟨m,true⟩ (route v) z) :
    Dock.Countdown (run x (3+2*v.length)) m (memory v (!(z.1 || z.2))) := by
  have c := (h.latch (by rw [routed])).2.2
  rw [routed,routed_time] at c
  exact c

theorem drive_latch (h : Cycle (pack ⟨m,true⟩ (route v) old) (cells ⟨m,true⟩ (route v)) d)
    (a b : Nat) :
    Dock.Countdown
      (run (view (setup ⟨m,true⟩ (route v) old d a b) (Bank.endAt d a b) ⟨m,true⟩ (route v))
        (3+2*v.length)) m (memory v (!old && Bank.test a b)) := by
  rw [←condition]
  exact (launch h a b).control

end Rule30.WriteChain.Weft
