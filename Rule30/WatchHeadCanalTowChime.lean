import Rule30.WatchHeadCanalTowResult

/-! The westbound marker changes site zero for the first time
26 ticks before its horizontal arrival. Every intervening output
is included, with arbitrary cells beyond its four known bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
namespace Chime
open Quick.Seven.Library
open Packet (Has)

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

private def agrees (d t : Nat) :=
  decide (d+t≤128 ∧ 128-d-t<(scan t).1 ∧
    (scan t).2.testBit (128-d-t)=Steer.base (0-(↑d+25*↑t)))

private theorem phases : ∀ k : Fin 3, ∀ t : Fin 65,
    (0<k.val ∨ t.val<39) → agrees (19*(k.val+1)) t.val=true := by decide +kernel

theorem near {k t : Nat} (h : Steer.Present x (19*↑(k+1:Nat)) false)
    (lt : t<65) (l : 0<k ∨ t<39) :
    run x t 0=Steer.wall (19*↑(k+1:Nat)+25*↑t) 0 := by
  by_cases f : t<19*(k+1)
  · exact h.shield _ _ (by omega)
  obtain ⟨p,q,e⟩ := of_decide_eq_true (phases ⟨k,by omega⟩ ⟨t,lt⟩ l)
  change 128-19*(k+1)-t<(scan t).1 at q
  have r := covered h t (by omega) _ q
  rw [show 19*↑(k+1:Nat)-128+↑t+↑(128-19*(k+1)-t:Nat)=(0:Int) by omega] at r
  apply r.symm.trans
  simpa only [Steer.wall,Int.natCast_mul] using e

theorem change (h : Steer.Present x 19 false) :
    run x 39 0=true ∧ Steer.wall (19+25*39) 0=false := by
  have r := covered h 39 (by decide) 70 (by decide +kernel)
  rw [show (19:Int)-128+↑(39:Nat)+↑(70:Nat)=0 by decide] at r
  exact ⟨r.symm.trans (by decide +kernel),by decide⟩

end Chime
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
