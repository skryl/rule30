import Rule30.LampStopSailStage

/-!
Site 117 is the physical cursor of the last displayed row, with
inverted polarity. It enters two ticks after the register arrives.
Changing only that cursor reverses the entire infinite train.
The original run and the comparison are monitored from time zero.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000

def intervene (bs : Word) (n t : Nat) :=
  let x := (code n).row bs
  let s := atTime bs.length n
  if t<s then run x t else run (flip (run x s)) (t-s)

theorem shifted (l n : Nat) : post l n n=111 := by
  rw [post,width,Nat.add_sub_cancel_left];rfl

theorem used (x : Row) (l n : Nat) (y : Bool) :
    (project x l n n y).phase=Weave.slot (!x 117) := by
  simp only [project,bank,shifted];rfl

theorem atCursor (bs : Word) (n : Nat) :
    let x := (code n).row bs
    let s := atTime bs.length n
    run x s 117=(!Shuttle.parity bs) ∧
    (run x s 117=true ↔ Halts CTS.next CTS.halted (Shuttle.source bs)) := by
  dsimp only
  rw [atTime,run_add,cursorBit (ready bs n),Shuttle.parity,Shuttle.halts,
    Bool.not_eq_true',decide_eq_false_iff_not]
  exact ⟨rfl,by omega⟩

theorem only (bs : Word) (n : Nat) (i : Int) :
    let s := atTime bs.length n
    intervene bs n s i=if i=117 then !run ((code n).row bs) s i else run ((code n).row bs) s i := by
  dsimp only
  rw [intervene,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,flip]

theorem compared (bs : Word) (n t : Nat) :
    pulse.fires (intervene bs n t) ↔ date bs.length n≤t ∧
      (t-date bs.length n)%17=0 ∧ ¬Halts CTS.next CTS.halted (Shuttle.source bs) := by
  have e : date bs.length n=atTime bs.length n+235 := by
    unfold date atTime ticks width;omega
  simp only [intervene]
  by_cases g : t<atTime bs.length n
  · rw [if_pos g,train]
    simp [show ¬date bs.length n≤t by omega]
  have v : Has (flip (run ((code n).row bs) (atTime bs.length n))) (-213) 339
      (changed (Shuttle.parity bs)) := by
    rw [atTime,run_add]
    exact replace (ready bs n)
  have w : Controller (flip (run ((code n).row bs) (atTime bs.length n))) 214 (atTime bs.length n) := by
    intro i
    rw [flip,if_neg (by omega)]
    exact pilot _ _ i
  have a : atTime bs.length n%12=2 := by unfold atTime ticks;omega
  rw [if_neg g,control v a w,Nat.sub_sub,←e,show 235≤t-atTime bs.length n ↔ date bs.length n≤t by omega,
    Shuttle.halts,Shuttle.parity,decide_eq_true_eq,
    show bs.count false%2=0 ↔ ¬bs.count false%2=1 by omega]

theorem reversal (bs : Word) (n : Nat) :
    (∃ t,pulse.fires (intervene bs n t)) ↔ ¬pulse.eventually ((code n).row bs) := by
  rw [detects]
  constructor
  · rintro ⟨t,h⟩;exact ((compared _ _ _).mp h).2.2
  exact fun h => ⟨date bs.length n,(compared _ _ _).mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem fourthCursor (bs : Word) (i : Int) :
    let x := (code 1).row bs
    let s := calendar bs.length 4
    (decode (run x s) bs.length 1 4).phase=Weave.slot (!run x s 117) ∧
    intervene bs 1 s i=(if i=117 then !run x s i else run x s i) ∧
    ((∃t,pulse.fires (intervene bs 1 t)) ↔ ¬pulse.eventually x) :=
  ⟨used _ _ _ _,only _ _ _,reversal _ _⟩

end Rule30.LampStop.Sail
