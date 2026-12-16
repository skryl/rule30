import Rule30.CopperGuardStampFind

/-! An all-time fixed two-site test. The same predicate on
n+20 successive samples applies at every start, without a clock. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

variable {x : Row} {a i : Int} {t n : Nat} {s z : Trace}

def Clear (s : Trace) (n : Nat) := ∀d : Fin (n+1), ∀v : Fin 11,
    3≤d.val → Fix s n d.val v.val → cell s (d.val-3) v.val=true

instance (s : Trace) (n : Nat) : Decidable (Clear s n) := by unfold Clear;infer_instance

def alarm (n : Nat) (s : Trace) := decide (¬Clear s n)

theorem localTest (e : Same s z (n+19)) : alarm n s=alarm n z := by
  have g : Clear s n ↔ Clear z n := by
    unfold Clear
    apply forall_congr'
    intro d
    apply forall_congr'
    intro v
    rw [retain e,copy e (d:=d.val-3) (u:=v.val) (by omega)]
  simp only [alarm,g]

def listen (x : Row) (i : Int) (n t : Nat) := alarm n (record (run x) i t)

theorem report (h : Ready x a) (e : Until x a t) (b : a+3≤i) (w : i≤a+↑n) :
    listen x i n t=true ↔ Low x a (visit t) := by
  have f (d v : Nat) (p : i-↑d=a) (q : v=delay t) :
      cell (record (run x) i t) (d-3) v=run x (11*visit t) (a+3) := by
    rw [decode (orbit x i),q,(bound t).2,show i-↑(d-3:Nat)=a+3 by omega]
  have g : Clear (record (run x) i t) n ↔ run x (11*visit t) (a+3)=true := by
    constructor
    · intro c
      have l : i-↑(i-a).toNat=a := by omega
      rw [←f _ _ l rfl]
      exact c ⟨(i-a).toNat,by omega⟩ ⟨delay t,by have := (bound t).1;omega⟩
        (by dsimp;omega) ((locate h e (by omega) w).mpr ⟨l,rfl⟩)
    intro p d v _ u
    obtain ⟨r,l⟩ := (locate h e (by omega) w).mp u
    rw [f _ _ r l,p]
  simp only [listen,alarm,decide_eq_true_eq,g,Low,Bool.not_eq_true]

end Rule30.Copper.GuardStamp
