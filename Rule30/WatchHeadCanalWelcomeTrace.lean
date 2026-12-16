import Rule30.WatchHeadCanalWelcomeRelay

/-! Exact site history in the last two laps. The distance-22
trace has five glitches and then returns to the plate. The
ordinary phase-71 event arrives only after recovery. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library
open Packet (Has)

namespace Trace
private def scan : Nat → Nat × Nat
  | 0 => (132,0x830b398ecce7693b9c97e473f81f4e061)
  | k+1 =>
    let (n,z) := scan k
    (n-(if z.testBit (n-1) then 1 else 2),Plan.Packed.update 1 z)

set_option maxRecDepth 14000
set_option maxHeartbeats 16000000
set_option Elab.async false

private theorem valid : ∀k : Fin 65,
    Steer.Cone.test (scan k.val).1 (scan k.val).2 1 (scan (k.val+1)).1=true := by
  decide +kernel

private theorem data :
    ∀i : Fin 128, (scan 0).2.testBit i.val=Steer.base (↑i.val-128) := by decide +kernel

variable {x : Row} {j : Int}

private theorem covered (h : Steer.Present x j false) (t : Nat) (l : t≤65) :
    Has (run x t) (j-128+↑t) (scan t).1 (scan t).2 := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.add_zero]
    intro i hi
    change i<132 at hi
    by_cases g : i<128
    · rw [h.below _ (by omega),Steer.wall,show j-128+↑i-j=↑i-128 by omega]
      exact data ⟨i,g⟩
    have a : (scan 0).2.testBit i=(8:Nat).testBit (i-128) :=
      (show ∀u : Fin 4,(scan 0).2.testBit (128+u.val)=(8:Nat).testBit u.val by decide +kernel)
        ⟨i-128,by omega⟩ |> fun e => by rwa [Nat.add_sub_of_le (by omega : 128≤i)] at e
    rw [a,show j-128+↑i=j+↑(i-128:Nat) by omega]
    exact h.window (i-128) (by change i-128<4;omega)
  | succ t ih =>
    have r := Steer.Cone.sound (ih (by omega)) (valid ⟨t,by omega⟩)
    rw [←run_add] at r
    rw [Int.natCast_succ,←Int.add_assoc]
    simpa only [Int.natCast_one] using r


def noise (t : Nat) := decide (t=44 ∨ t=46 ∨ t=48 ∨ t=49 ∨ t=60)
def flip (k t : Nat) := if k=0 ∨ k=1 then noise t else false

private def checked (k t : Nat) :=
  let d := 19*k+3
  decide (d+t≤128 ∧ 128-d-t<(scan t).1 ∧
    (scan t).2.testBit (128-d-t)=
      (Steer.base (0-(↑d+25*↑t)) ^^ flip k t))

private theorem matrix : ∀k : Fin 4, ∀ t : Fin 65,
    (0<k.val ∨ t.val<8) → checked k.val t.val=true := by decide +kernel

theorem single {k t : Nat} (h : Steer.Present x j false)
    (lt : t<65) (l : 0<k ∨ t<8) :
    run x t (j-(19*↑k+3))=(Steer.wall (j+25*↑t) (j-(19*↑k+3)) ^^ flip k t) := by
  by_cases f : t<19*k+3
  · have b : flip k t=false := by
      unfold flip noise
      split
      · rw [decide_eq_false (by omega)]
      rfl
    rw [h.shield _ _ (by omega),b,Bool.xor_false]
  obtain ⟨_,q,e⟩ := of_decide_eq_true (matrix ⟨k,by omega⟩ ⟨t,lt⟩ l)
  change 128-(19*k+3)-t<(scan t).1 at q
  have r := covered h t (by omega) _ q
  rw [show j-128+↑t+↑(128-(19*k+3)-t:Nat)=j-(19*↑k+3) by omega] at r
  apply r.symm.trans
  apply Eq.trans e
  unfold Steer.wall
  rw [show j-(19*↑k+3)-(j+25*↑t)=0-(↑(19*k+3:Nat)+25*↑t) by omega]

end Trace
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
