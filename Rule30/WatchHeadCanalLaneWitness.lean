import Rule30.WatchHeadCanalLaneSignal

/-! The moving header can have period 18 modulo the western
spatial period 533. Every dyadic multiple changes a known western
site on both installations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)

private def shift : Nat → Nat
  | 155 | 310 | 163 | 119 | 238 | 305 | 332 | 361 | 189 | 223
  | 446 | 359 | 370 | 207 | 414 => 1
  | 72 | 166 | 497 | 228 | 225 | 367 | 201 => 2
  | 77 | 131 | 490 | 9 => 3
  | 245 | 447 => 4
  | 36 | 154 => 5
  | _ => 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem test : ∀ j : Fin 60,
    let t := 18*2^j.val%533
    ground t (shift t)≠ground 0 (t+shift t) := by decide +kernel

theorem unequal (m j : Nat) :
    let t := P m*2^j
    ground t (shift (t%533))≠ground 0 (t%533+shift (t%533)) := by
  intro t
  have e : t%533=18*2^(j%60)%533 := by
    rw [show t=P m*2^j from rfl,Nat.mul_mod,residue,show P m%533=18%533 by unfold P span;omega,
      ←Nat.mul_mod]
  have h := test ⟨j%60,by omega⟩
  dsimp only at h
  rw [←e] at h
  simpa only [ground,field,show t%533%13=t%13 by omega] using h

def reach (b r : Int) (t : Nat) :=
  533*((t+(b-r).toNat)/533+1)+shift (t%533)

def witness (b r : Int) (t : Nat) := (r-b+↑(reach b r t)+↑t).toNat

theorem witnessAt {x : Row} {b : Int} (h : Lower x b 0) (r : Int) (m j : Nat) :
    let t := P m*2^j
    frame x t (r-↑(witness b r t))≠x (r-↑(witness b r t)) := by
  intro t
  have a : t≤reach b r t := by unfold reach;omega
  have v (u : Nat) : r-↑(witness b r u)=b-↑(reach b r u)-↑u := by unfold witness reach;omega
  rw [v t,frame,Int.sub_add_cancel,h.unreached _ _ a,
    show b-↑(reach b r t)-↑t=b-↑(t+reach b r t:Nat) by omega,h]
  rw [←period,←period 0,show reach b r t%533=shift (t%533)%533 by unfold reach;omega,
    show (t+reach b r t)%533=(t%533+shift (t%533))%533 by unfold reach;omega,period,period 0]
  exact unequal m j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
