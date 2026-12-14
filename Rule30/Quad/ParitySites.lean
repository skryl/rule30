import Rule30.Quad.ParityChoice

/-!
For either carrier, including right after a report, one of only
three physical sites directly controls the next read. The two
trajectories require no further interventions.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (AtRead processor alarm)
open Station (Ready)
open Motion (Left)
open Center.Cycle (Member)
open Center.Masks (repeatBlock)

private def first20 := Motion.words 20 0x7fff5 0
private def first5 := Motion.words 5 0x1 0x10
private def first7 := Motion.words 7 0x70 0xf
private def last3 := Motion.words 3 0x7 0
private def last10 := Motion.words 10 0x3f0 0xf
private def last15 := Motion.words 15 0x7e01 0x1f0

private def short := both 16 3 last3
private def medium := both 16 4 last10 ||| Motion.scan 16 short first7
private def long := both 16 6 last15 ||| Motion.scan 16 medium first5
private def entry (b : Bool) := repeatBlock 8192 (ReturnMemory.outgoing b) 3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checked (b : Bool) :
    entry b &&& Motion.scan 16 long first20=entry b := by decide +revert +kernel

private def finalWire := Adapter.entry (Compact.driver.run Compact.plan)
private def script (s : Motion.Script) := Motion.code finalWire s

variable {x : Row} {b : Bool}

private theorem initial (h : Ready x processor b) : Member x 0 16 (entry b) := by
  have e : Center.Reverse.word x 1 16 % 8192=Center.Reverse.word x 1 13 := by
    rw [show 8192=2^13 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : i<13
    · rw [decide_eq_true lt,Bool.true_and,Center.word_bit _ _ lt,
        Center.word_bit _ _ (by omega)]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Member,Int.zero_add,entry,Center.Masks.repeat_bit,e,decide_eq_true
    (show Center.Reverse.word x 1 16<8192*2^3 from Center.Reverse.short _ _ _),Bool.true_and]
  exact h.data

def Pair (u v : Row) := AtRead u ∧ AtRead v ∧ v 1=(!(u 1))

def alternative (x : Row) (d j : Nat) :=
  run (toggle (run x (35-d)) ↑j) d

private theorem single {s : Motion.Script} {d j k t : Nat}
    (p : Left (run x t) 0 (script s)) (h : Member (run x t) 0 16 (both 16 k s))
    (lt : k<16) (len : s.length=d) (pos : (1:Int)+↑k=↑j) (e : t+d=35) :
    Pair (run x 35) (alternative x d j) := by
  have q := sound (s:=s) (t:=finalWire) p lt h
  rw [len,pos,←run_add,e] at q
  rw [alternative,show 35-d=t by omega]
  exact q

theorem choose (h : Ready x processor b) :
    Pair (run x 35) (alternative x 15 7) ∨
    Pair (run x 35) (alternative x 10 5) ∨
    Pair (run x 35) (alternative x 3 4) := by
  have z := h.left
  rw [←Station.fixed] at z
  have s : Left x 0 (Motion.code (script last15) first20) := z
  have p : Left (run x 20) 0 (script last15) ∧ Member (run x 20) 0 16 long :=
    s.execute (by decide : 0<16) (Motion.restrict (initial h) (checked _))
  rcases either p.2 with v|v
  · left
    exact single (k:=6) p.1 v (by decide) rfl (by decide) (by decide)
  right
  have u : Left (run x 20) 0 (Motion.code (script last10) first5) := p.1
  have q : Left (run (run x 20) 5) 0 (script last10) ∧
      Member (run (run x 20) 5) 0 16 medium := u.execute (by decide) v
  rw [←run_add,show 20+5=25 by decide] at q
  rcases either q.2 with r|r
  · left
    exact single (k:=4) q.1 r (by decide) rfl (by decide) (by decide)
  right
  have w : Left (run x 25) 0 (Motion.code (script last3) first7) := q.1
  have d : Left (run (run x 25) 7) 0 (script last3) ∧
      Member (run (run x 25) 7) 0 16 short := w.execute (by decide) r
  rw [←run_add,show 25+7=32 by decide] at d
  exact single (k:=3) d.1 d.2 (by decide) rfl (by decide) (by decide)

theorem Pair.detector {u v : Row} (h : Pair u v) :
    alarm.fires v ↔ ¬alarm.fires u := by
  rw [Compact.fires,Compact.fires,and_iff_right h.1.marker,and_iff_right h.2.1.marker,h.2.2]
  simp

theorem finish (h : AtRead x) : Ready (run x 237) processor (!(x 1)) := by
  have i := Adapter.input (j:=1) h
  have m := processor.execute (v:=Compact.plan) (b:=x 1) i
  change Left (run (run x 10) 17) (-21) Compact.plan ∧
    ReturnMemory.Out (run (run x 10) 17) (-21) (!(x 1)) at m
  have z := m.2.advance (y:=Station.wire processor) (k:=21) m.1 (Station.head processor)
  rw [←run_add,←run_add] at z
  exact ⟨z.1,z.2⟩

theorem Pair.restore {u v : Row} (h : Pair u v) :
    Ready (run v 237) processor (u 1) ∧ Window (run v 271) := by
  have k := finish h.2.1
  rw [h.2.2,Bool.not_not] at k
  exact ⟨k,by rw [show 271=237+34 by decide,run_add];exact expose k⟩

end Rule30.Quad.Parity.Choice
