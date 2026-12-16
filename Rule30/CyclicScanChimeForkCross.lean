import Rule30.CyclicScanChimeForkLock

/-! The prehistory already excludes all reports through the last unaffected windows. Three more possible starts overlap the edit and are ruled out by the contact trace. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

theorem nearby (x : Row) (s : Nat) (i : Int) (h : i-↑s> -6) :
    run (edit x (-6)) s i=run x s i := by
  induction s generalizing i with
  | zero => rw [run,run,edit,if_neg (by omega)]
  | succ s ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem before (x : Row) (h : t+3<a) :
    sample (fork x a) t ↔ seen x t := by
  have z (i : Fin 9) : fork x a (t+i.val) (-4)=run x (t+i.val) (-4) := by
    by_cases b : t+i.val<a+3
    · rw [fork,splice.left b]
    obtain ⟨s,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    rw [f,fork,splice.right,run_add x (a+3) s,nearby _ _ _ (by omega)]
  simp only [sample,seen,z]

theorem lastThree : ∀p ∈ [0x390,0x859ec6], ∀d : Fin 4, d.val≠0 →
    ¬∀i : Fin 5, Nat.testBit p i.val=signal (d.val+i.val) := by
  decide +kernel

theorem cross (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k≤w.count true) (r : t<stop k w.length) :
    ¬sample (fork x (stop k w.length)) t := by
  by_cases b : t+3<stop k w.length
  · rw [before _ b]
    rcases (show k=w.count true ∨ k<w.count true by omega) with z|z
    · exact tiedBefore e z.symm r
    exact lateBefore e z r
  let a := stop k w.length
  obtain ⟨p,hp,f⟩ : ∃p ∈ [0x390,0x859ec6], ∀i<5,
      fork x a (a+i) (-4)=Nat.testBit p i := by
    rcases (show k=w.count true ∨ k<w.count true by omega) with z|z
    · exact ⟨0x390,by decide,fun i hi => (opened e l z.symm).2 i (by omega)⟩
    exact ⟨0x859ec6,by decide,fun i hi => (clamped e l z).2.1 i (by omega)⟩
  intro q
  apply lastThree p hp ⟨a-t,by unfold a;omega⟩ (by dsimp;unfold a;omega)
  intro i
  rw [←f _ i.isLt]
  have g := q ⟨a-t+i.val,by unfold a;omega⟩
  dsimp only at g ⊢
  rw [show t+(a-t+i.val)=a+i.val by unfold a;omega] at g
  exact g

end Rule30.CyclicScan.Chime
