import Rule30.CompassBellApertureSevenSoundPowerAlarm

/-! Remove just the true empty-tape cell. This erases every
empty parse, restores both rhythms forever and silences the
receivers. A flip on a negative input causes a break. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open SparseTag (Bits)

def edited (w : Bits) := Canal.Fork.cut (clock w) (site w.length (bracket w)) (time w)

variable (w : Bits)

theorem flip :
    edited w=flipCell (run (physical w) (time w)) (pin w) := by
  rw [edited,Canal.Fork.cut,position,(seed _).2]

theorem single (i : Int) :
    edited w i≠run (code.row w) (time w) i ↔ i=pin w := by
  by_cases h : i=pin w <;> simp [encoded,flip,flipCell,Tower.trial,h]

theorem erasedEarly (h : Power (number w)) {t : Nat} (l : t≤time w) (k : Nat) :
    let c := clock w
    c.parse (Canal.Fork.viewed c (site w.length (bracket w)) t (time w-t)) k []=false := by
  let c := clock w
  have m := Canal.Fork.contrast (c:=c) (r:=3*trial w+2) (m:=age w)
    (t:=t) (d:=time w-t) (by rw [Nat.add_sub_of_le l];unfold c;rw [speed,time])
  apply Bool.eq_false_iff.mpr
  intro a
  have u := ForwardLoom.Glass.address (trueEmpty w h) a (fun r b =>
    m.2 _ (Int.lt_trans (c.decrease (3*trial w+1)) b))
  subst k
  have g := localAt w (Nat.le_refl _)
  exact m.1 ((g _ _ a).trans (g.fired (trueEmpty w h)).symm)

theorem erased (h : Power (number w)) (k : Nat) :
    let c := clock w
    c.parse (Canal.Fork.viewed c (site w.length (bracket w)) (time w) 0) k []=false := by
  have g := erasedEarly w h (Nat.le_refl _) k
  rw [Nat.sub_self] at g
  exact g

theorem switched (j : Nat) :
    Shell.Input (view (edited w) j) (Shell.base (time w) (offset w+j)) (!(signal w)) := by
  have e : ∀i<pin w,edited w i=run (physical w) (time w) i := by
    intro i r
    rw [flip,flipCell,Tower.trial,if_neg (by omega)]
  have g := Transfer.Data.free (entered w) e j
  have u : run (physical w) (time w) (pin w)=signal w := (entered w).2
  change Shell.Input _ _ (edited w (pin w)) at g
  rw [show edited w (pin w)=(!(signal w)) by
    rw [flip,flipCell,Tower.trial,if_pos rfl,u]] at g
  exact g

theorem preserved (h : Power (number w)) (j : Nat) :
    let y := view (edited w) j
    Landing.InPhase y (time w) ∧ Two.QuietBoth y (time w) ∧ ¬alarmBit.eventually y := by
  have g := switched w j
  rw [(calibrated w).mpr h] at g
  exact ⟨Shell.kept g,(Two.switched g).2.2.2 rfl,
    fun u => Bool.false_ne_true ((Shell.control g).1.mp u)⟩

theorem induced (h : ¬Power (number w)) (j : Nat) :
    let y := view (edited w) j
    let r := firstLoss w+1677*j-time w
    alarmBit.fires (run y r) ∧ (∀i<r,face (run y i)=beat (time w+i)) ∧
      Echo.triple.fires (run y (r+12)) ∧ Echo.low (run y (r+12)) ∧
      Two.alarm.fires (run y (r+98)) ∧ Two.low (run y (r+97)) := by
  dsimp only
  rw [show firstLoss w+1677*j=Shell.date (time w) (offset w+j) by
    unfold firstLoss Shell.date;omega]
  have g := switched w j
  rw [Bool.eq_false_iff.mpr (fun u => h ((calibrated w).mp u))] at g
  exact ⟨(Shell.changed g).1,(Shell.changed g).2,Two.induced g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
