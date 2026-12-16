import Rule30.MovingReelSparkBell

/-!
Site 9 holds the generated bit indefinitely at every tick of the
143-step clock. Site 5 is the independent current input. Neither
read uses a data-dependent time or position.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Center.Reverse (word short)
open Cancel.Feedback
open Cascade (Ready Stamp Low Spaced gap layout reference pull mask)

variable {z : Row} {s n i t : Nat} {u v : Word} {a b : Bool} {j : Int}

theorem yet (n : Nat) (u : Word) :
    slots n u=[] ∨ ∃i ns,slots n u=key i::ns ∧ n≤i := by
  induction u generalizing n with
  | nil => exact .inl rfl
  | cons b u ih =>
    cases b
    · rw [slots]
      rcases ih (n+1) with e|⟨i,ns,e,l⟩
      · exact .inl e
      exact .inr ⟨i,ns,e,by omega⟩
    exact .inr ⟨_,_,rfl,Nat.le_refl _⟩

theorem ahead (u : Word) (l : 5-↑(clock n)+↑s<j) :
    layout 0 s (slots n u) j=run ether s j := by
  rcases yet n u with e|⟨i,ns,e,g⟩
  · rw [e,layout]
  have w : clock n≤clock i := by rw [(dates n).1,(dates i).1];omega
  unfold clock at *
  have q := (pull (reference 0 s (key i)) (gap 0 s (key i))
    (layout 0 (finish 0 (key i)) ns)).2 0 (Nat.zero_le _) j
      (by unfold gap finish;omega)
  rw [run,run,reference,behind _ _ (by unfold ray;omega)] at q
  rw [e,layout];exact q

def baseline (s : Nat) (z : Row) (a : Bool) :=
  if a then mask s (run z s) else run ether s

theorem Port.shadow (h : Port z s n u a) (l : s≤t) (g : 5-↑(clock n)+↑t<j) :
    run z t j=run (baseline s z a) (t-s) j := by
  conv => lhs;rw [←Nat.add_sub_of_le l,run_add]
  apply light_cone
  intro i w _
  cases a
  · rw [h.openField,baseline,if_neg (by decide),ahead (n:=n) _ (by omega)]
  rw [baseline,if_pos rfl,mask]
  split
  · rename_i f
    rw [h.ready.1 i f,ahead (n:=n) _ (by omega)]
  rfl

theorem Port.hold (h : Port z s n u a) (l : s≤t) (w : t≤clock n) (p : t%11=6) :
    run z t 6=false ∧ run z t 9=a := by
  rw [h.shadow l (by omega),h.shadow l (by omega)]
  cases a
  · rw [baseline,if_neg (by decide),←run_add,Nat.add_sub_of_le l,periodic,periodic,
      Rotor.Front.Pair.Compass.Queue.Flare.same (j:=252) (by omega),Rotor.Front.Pair.Compass.Queue.Flare.same (i:=12+39*↑t+9) (j:=255) (by omega)]
    decide +kernel
  have m := (h.ready.2.after (t-s)).2
  rw [Nat.add_sub_of_le l,p] at m
  rw [baseline,if_pos rfl]
  have q := (by decide +kernel : ∀w : Fin 512,(Cancel.limit 6).testBit w.val=true →
    w.val.testBit 0=false ∧ w.val.testBit 3=true)
    ⟨word (run (mask s (run z s)) (t-s)) 6 9,short ..⟩ m
  dsimp only at q
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at q
  exact q

theorem Port.blank (h : Port z s n u a) (l : s≤t) (w : t<clock n) (p : t%11=6) :
    run z t 5=false := by
  rw [h.shadow l (by omega)]
  cases a
  · rw [baseline,if_neg (by decide),←run_add,Nat.add_sub_of_le l,periodic,Rotor.Front.Pair.Compass.Queue.Flare.same (j:=251) (by omega)]
    decide +kernel
  rw [baseline,if_pos rfl,(h.ready.2.after (t-s)).1 _ (by decide),
    Nat.add_sub_of_le l,p]
  decide +kernel

theorem Port.pins (h : Port z s n (b::u) a) :
    run z (clock n) 9=a ∧ run z (clock n) 5=b := by
  have l := h.room
  have m : clock n%11=6 := by rw [(dates n).1];omega
  refine ⟨(h.hold (by omega) (Nat.le_refl _) m).2,?_⟩
  cases b
  · exact h.skip.blank (by omega) (by rw [(dates n).1,(dates (n+1)).1];omega) m
  cases a
  · rw [h.low (by omega) (by rw [(dates n).2];omega) (by rw [(dates n).2];omega),clock,
      ←Nat.add_zero (visit _ _),(ends _ _ (by decide)).1,armed]
    decide +kernel
  have q : Ready 0 s (key n::slots (n+1) u) (run z s) := h.ready
  have e : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) l
  have b := (q.pins e (Nat.le_refl _)).2.1
  rw [Cascade.look,←run_add,Nat.add_sub_of_le e] at b
  exact b.trans (decide_eq_true rfl)

end Rule30.MovingReel.Spark
