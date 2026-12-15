import Rule30.WatchHeadCanalRun
import Rule30.WatchHeadSirenWall

/-! The 533-site medium admits the full moving Queue. Every doubled
strobe sees an explicit discrepancy in the still untouched west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Ruler (frame)

theorem period (t i : Nat) : ground t (i%533)=ground t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<533
    · rw [Nat.mod_eq_of_lt h]
    rw [show i%533=(i-533)%533 by omega,ih (i-533) (by omega),ground,ground,field,field,
      ←periodic (i-533),show i-533+533=i by omega]

theorem Lower.unreached {x : Row} {b : Int} (h : Lower x b 0) (t i : Nat) (l : t≤i) :
    run x t (b-i)=ground t i := by
  induction t generalizing i with
  | zero => exact h _
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [run,Rule30.step,show b-↑(i+1:Nat)-1=b-↑(i+2:Nat) by omega,
        show b-↑(i+1:Nat)+1=b-↑i by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      have a := back t (i+1)
      have c := back t i
      change localRule (field t (i+2)).1 _ _=_
      rw [a]
      simp only [Watched.Control.push,localRule,show (field t (i+1)).2=ground t i from
        congrArg Prod.snd c,show (field t (i+1)).1=ground t (i+1) from rfl]
      exact (show ∀ p q r : Bool,((p^^(q||r))^^(q||r))=p by decide) _ _ _

def extra : Nat → Nat
  | 1 | 4 | 8 | 365 | 165 | 254 | 433 | 333 | 531 | 405 | 277 | 42
  | 139 | 46 | 279 | 50 | 400 => 1
  | 2 | 449 | 394 | 487 | 508 | 133 | 529 | 21 | 368 | 200 => 2
  | 255 | 330 | 278 | 406 | 25 | 100 => 3
  | 441 | 483 => 4
  | 517 => 6
  | _ => 0

theorem residue (j : Nat) : 2^j%533=2^(j%60)%533 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,←Nat.mul_mod,←Nat.pow_succ]
    by_cases e : j%60=59
    · rw [e,show (j+1)%60=0 by omega]
    rw [show (j+1)%60=j%60+1 by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem mismatch : ∀ j : Fin 60,
    let t := 2^j.val%533
    ground t (extra t)≠ground 0 (t+extra t) := by decide +kernel

theorem distinct (j : Nat) :
    let t := 2^j
    ground t (extra (t%533))≠ground 0 (t%533+extra (t%533)) := by
  have h := mismatch ⟨j%60,by omega⟩
  dsimp only at h ⊢
  rw [←residue] at h
  simp only [ground,field,show (2^j%533)%13=2^j%13 by omega] at h
  exact h

def reach (b r : Int) (t : Nat) :=
  533*((t+(b-r).toNat)/533+1)+extra (t%533)

def witness (b r : Int) (t : Nat) := (r-b+↑(reach b r t)+↑t).toNat

theorem Lower.changed {x : Row} {b : Int} (h : Lower x b 0) (r : Int) (j : Nat) :
    frame x (2^j) (r-↑(witness b r (2^j)))≠x (r-↑(witness b r (2^j))) := by
  let t := 2^j
  have a : t≤reach b r t := by unfold reach;omega
  have v (u : Nat) : r-↑(witness b r u)=b-↑(reach b r u)-↑u := by unfold witness reach;omega
  rw [v t,frame,Int.sub_add_cancel,h.unreached _ _ a,
    show b-↑(reach b r t)-↑t=b-↑(t+reach b r t:Nat) by omega,h]
  rw [←period,←period 0,show reach b r t%533=extra (t%533)%533 by unfold reach;omega,
    show (t+reach b r t)%533=(t%533+extra (t%533))%533 by unfold reach;omega,period,period 0]
  exact distinct j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
