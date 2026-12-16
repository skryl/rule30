import Rule30.WatchHeadCanalTwinGateRailPorts

/-! A final eleven-bit lock proves silence at every station farther
west. The modified packet itself can still give an intermediate hit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Packet
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 14000000

def closes : Nat → Stage → List Stage → Bool
  | t,d,[] => decide (11≤d.width) &&
      d.free.all fun v => decide (d.val v%2048∈Canal.safe (t%13))
  | t,d,e::es => d.valid e t && closes (t+1) e es

variable {x : Row} {b : Int} {t : Nat} {d : Stage} {ds : List Stage}

theorem blocked (h : Lower x b t) (p : d.holds x b) (q : closes t d ds=true) : Off x b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨v,hv,u⟩ := p
    rw [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    apply Locked.forever (t:=t)
    refine ⟨h,d.val v%2048,of_decide_eq_true (q.2 _ hv),?_⟩
    intro i hi
    change (_%2^11 : Nat).testBit i=_
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [closes,Bool.and_eq_true] at q
    obtain ⟨a,f,g⟩ := Stage.advance h p q.1
    have l : trace x b t 1 := ⟨fun i z => by rw [show i=0 by omega];exact ⟨h,a⟩,f⟩
    exact l.off (ih f g q.2)

theorem beforeClosed : closes 49 beforeStart beforePath=true := by decide +kernel
theorem pastClosed : closes 75 pastStart pastPath=true := by decide +kernel
theorem matchClosed : closes 63 matchTimeStart matchTimePath=true := by decide +kernel
theorem absentPulse : check 10 absentStart absentPath=true ∧ absentPath.length=79 :=
  by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
