import Rule30.TrackChimeDrumBoot

/-! The two unary timers and finite control need no external
appointments. All timer operations are still external to Rule 30. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 300000

variable (p : CTS.Program) (w : Word) (i : Nat)

def start := boot p w (Cone.row p w)
def result := observe p (cycle p (start p w) i)
def alarm := (result p w i).first≠bit (result p w i).world

theorem running : cycle p (start p w) i=ideal p w i := by
  rw [start,loaded]
  exact located p w i

theorem head : (result p w i).answer=(line p w i).head? := by
  rw [result,running,picked]

theorem change (r : Reply) :
    r.first≠bit r.world ↔ r.answer=none := by
  rw [Reply.answer,Ray.decode]
  cases r.first <;> cases bit r.world <;> simp

theorem terminal : alarm p w i ↔ line p w i=[] := by
  rw [alarm,change,head]
  cases line p w i <;> simp

theorem circuit :
    (∃i,alarm p w i) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  exists_congr fun k => terminal p w k

theorem repeats :
    (∃i,∀j,i≤j → alarm p w j) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  apply Iff.trans _ (Ray.permanent p w once)
  exact exists_congr fun k => forall_congr' fun j =>
    imp_congr_right fun _ => (terminal p w j).trans (Ray.terminal p w once j).symm

theorem skips (service : Nat → Prop) (live : ∀n,∃j,n≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ alarm p w j) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  apply Iff.trans _ (Ray.cofinal p w once service live cut)
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
    (terminal p w j).trans (Ray.terminal p w once j).symm

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def signal := alarm Penta.Fixed.source (Penta.Fixed.input q s) i

theorem universal : (∃i,signal i q s) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (circuit Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem forever : (∃i,∀j,i≤j → signal j q s) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (repeats Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (service : Nat → Prop) (live : ∀n,∃j,n≤j ∧ service j) (cut : Nat) :
    (∃j,cut≤j ∧ service j ∧ signal j q s) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (skips Penta.Fixed.source (Penta.Fixed.input q s) service live cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Drum
