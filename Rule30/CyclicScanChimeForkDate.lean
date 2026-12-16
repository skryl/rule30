import Rule30.CyclicScanChimeForkCross

/-! The two directions of one-site control. The first start is measured from initialization, even when its observation window crosses the intervention. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

def earliest (y : Nat → Row) (u : Nat) := sample y u ∧ ∀t, t<u → ¬sample y t

theorem starts (e : Calibrated x k w) (l : Lower x k w.length) (h : w.count true=k) :
    earliest (fork x (stop k w.length)) (stop k w.length+1) := by
  have q := (opened e l h).2
  constructor
  · intro i
    rw [Nat.add_assoc,q _ (by omega)]
    exact (by decide +kernel : ∀b : Fin 9,(0x390:Nat).testBit (1+b.val)=signal b.val) i
  intro u hu
  by_cases b : u<stop k w.length
  · exact cross e l (by omega) b
  rw [show u=stop k w.length by omega]
  intro z
  have g := z ⟨3,by decide⟩
  rw [q _ (by decide)] at g
  exact Bool.false_ne_true g

def afterBit (i : Nat) := if i<24 then (0x859ec6:Nat).testBit i else true

theorem quietCheck : ∀u : Fin 24,
    ¬∀i : Fin 9, afterBit (u.val+i.val)=signal i.val := by decide +kernel

theorem suppressed (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k<w.count true) (t : Nat) :
    ¬sample (fork x (stop k w.length)) t := by
  by_cases b : t<stop k w.length
  · exact cross e l (by omega) b
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  obtain ⟨_,p,q⟩ := clamped e l h
  intro z
  by_cases c : u<24
  · apply quietCheck ⟨u,c⟩
    intro i
    have g := z i
    rw [Nat.add_assoc] at g
    dsimp only
    rw [←g,afterBit]
    split
    next d => exact (p _ d).symm
    next d => exact (q _ (by omega)).symm
  have g := z ⟨0,by decide⟩
  rw [Nat.add_assoc,q _ (by omega)] at g
  exact Bool.false_ne_true g.symm

theorem controls (k : Nat) (w : List Bool) (h : k≤w.count true) :
    let x := (Difference.code k).row w
    let a := stop k w.length
    (run x (a+3) (-6)=decide (k<w.count true)) ∧
    ((∃ t, seen x t) ↔ run x (a+3) (-6)=true) ∧
    ((∃ t, sample (fork x a) t) ↔ run x (a+3) (-6)=false) := by
  rw [Difference.encoded]
  have e := Difference.upper k w
  have l := Difference.lower k w
  rcases (show w.count true=k ∨ k<w.count true by omega) with g|g
  · have b := (opened e l g).1
    exact ⟨b.trans (decide_eq_false (by omega)).symm,
      ⟨fun ⟨t,u⟩ => (silent e l g t u).elim,fun f => (Bool.false_ne_true (b.symm.trans f)).elim⟩,
      ⟨fun _ => b,fun _ => ⟨_,(starts e l g).1⟩⟩⟩
  have b := (clamped e l g).1
  exact ⟨b.trans (decide_eq_true g).symm,⟨fun _ => b,fun _ => ⟨_,(west e l g).1⟩⟩,
    ⟨fun ⟨t,u⟩ => (suppressed e l g t u).elim,fun f => (Bool.false_ne_true (f.symm.trans b)).elim⟩⟩

end Rule30.CyclicScan.Chime
