import Rule30.CopperGuardStampAlarm
import Rule30.CouplerWicketVeto
/-! Distinguish the first low itself from the ten possible
windows anticipating it. The diagnostic edit is tested with a fresh
window beginning at that low. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

open Coupler.Wicket (firstLow veto inhibited)
variable {x : Row} {a i : Int} {t k n : Nat} {s z : Trace}

def hit (n : Nat) (s : Trace) := alarm n s &&
  decide (¬∀d : Fin (n+1), ¬ Fix s n d.val 0)

def pulse (x : Row) (i : Int) (n t : Nat) := hit n (record (run x) i t)

theorem finite (e : Same s z (n+19)) : hit n s=hit n z := by
  have g : (∀d : Fin (n+1), ¬ Fix s n d.val 0) ↔ (∀d : Fin (n+1), ¬ Fix z n d.val 0) := by
    apply forall_congr'
    intro d
    rw [retain e]
  simp only [hit,g,localTest e]

theorem aligned (h : Ready x a) (e : Until x a t) (b : a+3≤i) (w : i≤a+↑n) :
    pulse x i n t=true ↔ Low x a (visit t) ∧ t=11*visit t := by
  have g : (¬∀d : Fin (n+1), ¬Fix (record (run x) i t) n d.val 0) ↔ t=11*visit t := by
    have l := (bound t).2
    constructor
    · intro u
      obtain ⟨j,y⟩ := Classical.not_forall.mp u
      have := ((locate h e (by omega) w).mp (Classical.not_not.mp y)).2
      omega
    intro u p
    apply p ⟨(i-a).toNat,by omega⟩
    exact (locate h e (by omega) w).mpr ⟨by dsimp;omega,by omega⟩
  rw [pulse,hit,Bool.and_eq_true,decide_eq_true_eq,g]
  exact and_congr_left' (report h e b w)

theorem first (h : Ready x a) (g : FirstLow x a k) (b : a+3≤i) (w : i≤a+↑n) :
    pulse x i n (11*k)=true ∧ ∀t<11*k,pulse x i n t=false := by
  have r (u : Nat) (l : u≤11*k) :=
    aligned h (t:=u) (fun j q => g.2 j (by omega)) b w
  constructor
  · rw [r _ (by omega),show visit (11*k)=k by unfold visit;omega]
    exact ⟨g.1,rfl⟩
  intro t l
  apply Bool.eq_false_iff.mpr
  intro y
  obtain ⟨p,q⟩ := (r t (by omega)).mp y
  exact g.2 _ (by omega) p

theorem iffLow (h : Ready x a) (b : a+3≤i) (w : i≤a+↑n) :
    (∃t,pulse x i n t=true) ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨t,y⟩
    by_cases r : ∃k,Low x a k
    · exact r
    exact ⟨_,((aligned h (t:=t) (fun j _ z => r ⟨j,z⟩) b w).mp y).1⟩
  intro e
  obtain ⟨_,g⟩ := firstLow e
  exact ⟨_,(first h g b w).1⟩

theorem edit (h : Ready x a) (g : FirstLow x a k) (b : a+3≤i) (w : i≤a+↑n) :
    pulse (veto (run x (11*k)) a) i n 0=false := by
  obtain ⟨p,l⟩ := inhibited (before h g.2) g.1
  apply Bool.eq_false_iff.mpr
  exact fun y => l ((aligned p (t:=0) (fun _ f => by omega) b w).mp y).1

end Rule30.Copper.GuardStamp
