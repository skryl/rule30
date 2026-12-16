import Rule30.CompassQueueFlareReelLatchEntry

/-! Clearing the high at site 9 in the one-pair state launches a canonical unrestricted Flare wave. The first missing high occurs exactly nineteen ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}

theorem Guard.six (h : Guard x 3) :
    x 6=false ∧ x 7=true ∧ x 8=false ∧ x 9=true ∧ x 10=false ∧ x 11=true := by
  have z (j : Nat) (l : j<6) : x (6+↑j)=(42:Nat).testBit j :=
    (word_bit x 6 l).symm.trans (by rw [h.high])
  exact ⟨z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide),
    z 4 (by decide),z 5 (by decide)⟩

theorem Guard.west (h : Guard x 3) : Base (Copy.flip x 9) 10 (48+39*9) := by
  intro i l
  by_cases g : i<6
  · rw [Copy.flip,if_neg (by omega),h.1 i g]
    exact same (by omega)
  rcases show i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega with rfl|rfl|rfl|rfl
  · rw [Copy.flip,if_neg (by decide),h.six.1];rfl
  · rw [Copy.flip,if_neg (by decide),h.six.2.1];rfl
  · rw [Copy.flip,if_neg (by decide),h.six.2.2.1];rfl
  rw [Copy.flip,if_pos rfl,h.six.2.2.2.1]
  rfl

private theorem landed (h : Guard x 3) :
    let y := run (Copy.flip x 9) 2
    y 8=false ∧ word y 9 3=2 := by
  obtain ⟨a,b,c,d,e,u⟩ := h.six
  dsimp only
  simp only [word,run,Rule30.step,localRule,Copy.flip,Int.reduceAdd,Int.reduceSub,
    Int.reduceEq,Bool.false_eq_true,if_true,if_false,a,b,c,d,e,u,
    Bool.not_true,Bool.true_or,Bool.or_true,Bool.false_or,Bool.or_false]
  exact ⟨rfl,rfl⟩

theorem Guard.send (h : Guard x 3) : Wave (run (Copy.flip x 9) 2) 9 0 := by
  rw [Wave,show center 9 0=9 by decide]
  constructor
  · intro i l
    by_cases g : i<8
    · rw [Cut.baseRun h.west 2 _ (by omega)]
      exact same (by unfold phase;omega)
    rw [show i=8 by omega,(landed h).1]
    rfl
  have w : ∀ u : Fin 32,u.val%8=2 → (flight 0).testBit u.val=true := by decide +kernel
  exact w ⟨word (run (Copy.flip x 9) 2) 9 5,short ..⟩ ((Port.shrink _ _ 5 3 (by decide)).trans (landed h).2)

theorem Guard.flight (h : Guard x 3) (t : Nat) :
    Wave (run (Copy.flip x 9) (2+t)) (Flare.site 0) t := by
  rw [run_add]
  simpa only [Nat.zero_add] using h.send.run t

theorem Guard.early_clock (h : Guard x 3) (l : t<19) :
    run (Copy.flip x 9) t 2=clock (9+t) := by
  by_cases e : t<2
  · rw [Cut.baseRun h.west _ _ (by omega),clock]
    exact same (by omega)
  obtain ⟨k,rfl⟩ : ∃k : Nat,t=2+k := ⟨t-2,by omega⟩
  by_cases g : k=16
  · subst k
    rw [Column.contact (h.flight 16) (by decide)]
    rfl
  rw [Column.incoming (h.flight k) (by unfold flightTime;omega),Column.idle,Column.offset,clock]
  exact same (by unfold Flare.site;omega)

theorem Guard.finish (h : Guard x 3) :
    let y := run (Copy.flip x 9)
    Full.detector.fires (y 18) ∧ y 19 2=false ∧ decode (y 19)=Reel.low [] := by
  dsimp only
  have w := h.flight 16
  rw [Wave,show center (Flare.site 0) 16=1 by decide] at w
  let y := run (Copy.flip x 9)
  have a : ∀ i : Fin 32,(Flare.flight 16).testBit i.val=true →
      (i.val.testBit 0=false ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false) ∧
      localRule (i.val.testBit 2) (i.val.testBit 3) (i.val.testBit 4)=true := by decide +kernel
  have p := a ⟨word (y 18) 1 5,short ..⟩ w.2
  dsimp only at p
  rw [word_bit _ _ (show 0<5 by decide),word_bit _ _ (show 1<5 by decide),
    word_bit _ _ (show 2<5 by decide),word_bit _ _ (show 3<5 by decide),
    word_bit _ _ (show 4<5 by decide)] at p
  refine ⟨(Full.panel _).mpr p.1,Column.contact (h.flight 17) (by decide),?_⟩
  have e : run (Copy.flip x 9) 19 4=true := p.2
  rw [decode,if_pos e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch
