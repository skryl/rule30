import Rule30.Quad.ParityEight

/-!
Direct control from both actual values at site 8. For a positive
read, the site works while zero eleven ticks earlier, and while one
at one of three offsets. For consecutive silent reads, it works
while zero seven ticks before the second and while one nine ticks
before the second.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (AtRead processor alarm)
open Station (Ready)
open Motion (Left)
open Center.Cycle (Member mask)
open Center.Masks (full zeroes zeroes_bit full_bit)

def Test (x : Row) (t d : Nat) (b : Bool) :=
  Sensitive x t d 8 ∧ run x (t-d) 8=b

private def start23 := Motion.words 23 0x17fff5 0
private def start24 := Motion.words 24 0x17fff5 0
private def start4 := Motion.words 4 0 0xe
private def start1 := Motion.words 1 0 1
private def end12 := Motion.words 12 0xfc0 0x3e
private def end11 := Motion.words 11 0x7e0 0x1f
private def end8 := Motion.words 8 0xfc 3
private def end7 := Motion.words 7 0x7e 1
private def wait10 := Motion.words 10 0x17 0x300
private def wait12 := Motion.words 12 0x17 0xf00
private def end9 := Motion.words 9 0x1f8 7
private def output := Adapter.entry (Compact.driver.run Compact.plan)
private def phase (s : Motion.Script) := Motion.code output s

def state (n : Nat) (v : Bool) :=
  if v then full n ^^^ zeroes n 7 else zeroes n 7
private def selected (n : Nat) (s : Motion.Script) (v : Bool) :=
  both n 7 s &&& state n v
private def ignore (n : Nat) (s : Motion.Script) (v : Bool) :=
  Motion.scan n (mask n false v) s
private def try8 := selected 13 end8 true ||| Motion.scan 13 (selected 13 end7 true) start1
private def try12 := selected 13 end12 true ||| Motion.scan 13 try8 start4
private def hi := ignore 13 end12 false ||| try12
private def lo := ignore 13 end11 false ||| selected 13 end11 false

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private theorem highCheck (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 hi start23=ReturnMemory.outgoing b :=
  by decide +revert +kernel

private theorem lowCheck (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 lo start24=ReturnMemory.outgoing b :=
  by decide +revert +kernel

private theorem sevenCheck :
    Tap.group true &&& Motion.scan 15 (selected 15 end7 false) wait12=Tap.group true :=
  by decide +kernel

private theorem nineCheck :
    Tap.group true &&& Motion.scan 15 (selected 15 end9 true) wait10=Tap.group true :=
  by decide +kernel

set_option maxRecDepth 3000
set_option maxHeartbeats 600000

variable {x : Row} {s : Motion.Script} {n d t k a : Nat} {b : Bool}

private theorem useSite (p : Left (run x k) 0 (phase s))
    (h : Member (run x k) 0 n (selected n s b))
    (lt : 7<n) (len : s.length=d) (when_ : k+d=t) : Test x t d b := by
  rw [Member,selected,Nat.testBit_and,Bool.and_eq_true] at h
  have q := sound (s:=s) (t:=output) p lt h.1
  rw [len,←run_add,when_,show (1:Int)+↑(7:Nat)=↑(8:Nat) by decide] at q
  rw [Test,Sensitive,show t-d=k by omega]
  refine ⟨⟨by omega,q⟩,?_⟩
  have v := h.2
  have c : (Center.Reverse.word (run x k) (0+1) n).testBit 7=run x k 8 :=
    Center.word_bit _ _ lt
  cases b <;> simp only [state,Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,full_bit,
    decide_eq_true (Center.Reverse.short _ _ _),zeroes_bit lt (Center.Reverse.short _ _ _),c]
    at v <;> simpa using v

private theorem retain (p : Left (run x k) 0 (phase s))
    (h : Member (run x k) 0 13 (ignore 13 s false ||| n))
    (hit : alarm.fires (run x t)) (when_ : k+s.length=t) :
    Member (run x k) 0 13 n := by
  rcases either h with bad|good
  · have z := p.execute (by decide : 0<13) (w:=mask 13 false false) bad
    have m := z.2
    have e : (Center.Reverse.word (run x t) (0+1) 13).testBit 0=run x t 1 := by
      simpa using Center.word_bit (run x t) (0+1) (show 0<13 by decide)
    rw [←run_add,when_,Member,mask,if_neg (by decide),if_neg (by decide),
      zeroes_bit (by decide) (Center.Reverse.short _ _ _),e,(Compact.fires.mp hit).2] at m
    contradiction
  exact good

theorem firedLow (h : Ready x processor b) (r : alarm.fires (run x 35)) :
    Test x 35 11 false := by
  have z := h.left
  rw [←Station.fixed] at z
  have p : Left x 0 (Motion.code (phase end11) start24) := z
  have k : Left (run x 24) 0 (phase end11) ∧ Member (run x 24) 0 13 lo :=
    p.execute (by decide : 0<13) (Motion.restrict h.data (lowCheck b))
  have w := retain (n:=selected 13 end11 false) k.1 k.2 r rfl
  exact useSite k.1 w (by decide) rfl (by decide)

theorem firedHigh (h : Ready x processor b) (r : alarm.fires (run x 35)) :
    Test x 35 12 true ∨ Test x 35 8 true ∨ Test x 35 7 true := by
  have z := h.left
  rw [←Station.fixed] at z
  have p : Left x 0 (Motion.code (phase end12) start23) := z
  have k : Left (run x 23) 0 (phase end12) ∧ Member (run x 23) 0 13 hi :=
    p.execute (by decide : 0<13) (Motion.restrict h.data (highCheck b))
  have w := retain (n:=try12) k.1 k.2 r rfl
  rcases either w with v|v
  · left;exact useSite k.1 v (by decide) rfl (by decide)
  right
  have u : Left (run x 23) 0 (Motion.code (phase end8) start4) := k.1
  have q : Left (run (run x 23) 4) 0 (phase end8) ∧
      Member (run (run x 23) 4) 0 13 try8 := u.execute (by decide) v
  rw [←run_add,show 23+4=27 by decide] at q
  rcases either q.2 with f|f
  · left;exact useSite q.1 f (by decide) rfl (by decide)
  right
  have a : Left (run x 27) 0 (Motion.code (phase end7) start1) := q.1
  have e : Left (run (run x 27) 1) 0 (phase end7) ∧
      Member (run (run x 27) 1) 0 13 (selected 13 end7 true) := a.execute (by decide) f
  rw [←run_add,show 27+1=28 by decide] at e
  exact useSite e.1 e.2 (by decide) rfl (by decide)

theorem silent (h : Tap.Window x) (q : ¬alarm.fires (run x 19)) :
    Test x 19 7 false ∧ Test x 19 9 true := by
  have b : x 15=true := by
    cases k : x 15
    · exact (q (h.report.mpr k)).elim
    rfl
  have m := Tap.member h
  rw [b] at m
  have v : Left x 0 (Motion.code (phase end7) wait12) := h.left
  have e : Left (run x 12) 0 (phase end7) ∧
      Member (run x 12) 0 15 (selected 15 end7 false) :=
    v.execute (by decide : 0<15) (Motion.restrict m sevenCheck)
  have u : Left x 0 (Motion.code (phase end9) wait10) := h.left
  have f : Left (run x 10) 0 (phase end9) ∧
      Member (run x 10) 0 15 (selected 15 end9 true) :=
    u.execute (by decide : 0<15) (Motion.restrict m nineCheck)
  exact ⟨useSite e.1 e.2 (by decide) rfl (by decide),useSite f.1 f.2 (by decide) rfl (by decide)⟩

end Rule30.Quad.Parity.Choice
