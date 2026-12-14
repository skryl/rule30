import Rule30.Quad.ParityTemporal

/-!
A bit at site 8 changes the following value there. For both possible
earlier values, a later substitution at site 8 sets the read to either
outcome. Thus restoring just this one later site always restores the
original read, despite the other differences still propagating.
-/
namespace Rule30.Quad.Parity.Choice.Link
open Compact (AtRead processor alarm)
open Station (Ready)
open Motion (Left)
open Center.Cycle (Member mask)
open Fresh (assign)

def recv (n : Nat) (s : Motion.Script) (input out : Bool) :=
  state n input &&& hits n 7 s out
def via (n : Nat) (m s : Motion.Script) (b : Bool) :=
  Motion.scan n (recv n s false b) m &&&
    perm n 7 (Motion.scan n (recv n s true (!b)) m)

private def start22 := Motion.words 22 0x17fff5 0
private def start10 := Motion.words 10 0x17 0x300
private def gap1 := Motion.words 1 0 0
private def gap2 := Motion.words 2 0 0
private def gapQ := Motion.words 2 0 3
private def end7 := Motion.words 7 0x7e 1
private def end11 := Motion.words 11 0x7e0 0x1f
private def end13 := Motion.words 13 0x1f80 0x7c
private def output := Adapter.entry (Compact.driver.run Compact.plan)

private def good := via 14 gap2 end11 true ||| Motion.scan 14 (via 14 gap1 end11 true) gap1
private def pass := Motion.scan 14 (mask 14 false false) end13 ||| good
private def entry (b : Bool) := Center.Masks.repeatBlock 8192 (ReturnMemory.outgoing b) 1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem hi (b : Bool) : entry b &&& Motion.scan 14 pass start22=entry b :=
  by decide +revert +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem lo :
    Tap.group true &&& Motion.scan 15 (via 15 gapQ end7 false) start10=Tap.group true :=
  by decide +kernel

variable {x : Row} {s m : Motion.Script} {n d k t a : Nat} {b i : Bool}

structure Receiver (x : Row) (d : Nat) (i b : Bool) : Prop where
  data : x 8=i
  read : AtRead (run x d)
  result : run x d 1=b
  changed : AtRead (run (toggle x 8) d)
  opposite : run (toggle x 8) d 1=(!b)

structure Chain (x : Row) (k d : Nat) (b : Bool) : Prop where
  original : Receiver (run x k) d false b
  flipped : Receiver (run (toggle x 8) k) d true (!b)

private theorem receives (p : Left x 0 (Motion.code output s))
    (h : Member x 0 n (recv n s i b)) (lt : 7<n) :
    Receiver x s.length i b := by
  rw [Member,recv,Nat.testBit_and,Bool.and_eq_true] at h
  have c : (Center.Reverse.word x (0+1) n).testBit 7=x 8 := Center.word_bit _ _ lt
  have v := h.1
  have e : x 8=i := by
    cases i <;> simp only [state,Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,
      Center.Masks.full_bit,decide_eq_true (Center.Reverse.short _ _ _),
      Center.Masks.zeroes_bit lt (Center.Reverse.short _ _ _),c] at v <;> simpa using v
  have r := Choice.result (b:=b) p lt h.2
  rw [show (1:Int)+↑(7:Nat)=8 by decide] at r
  exact ⟨e,r.1,r.2.1,r.2.2.1,r.2.2.2⟩

private theorem link (p : Left x 0 (Motion.code (Motion.code output s) m))
    (h : Member x 0 n (via n m s b)) (lt : 7<n) :
    Chain x m.length s.length b := by
  rw [Member,via,Nat.testBit_and,Bool.and_eq_true] at h
  have p' : Left (toggle x (1+↑(7:Nat))) 0 (Motion.code (Motion.code output s) m) := by
    intro r
    rw [toggle,assign,if_neg (by omega),p]
  have pos : 0<n := by omega
  have r := p.execute pos (w:=recv n s false b) h.1
  have z := p'.execute pos (w:=recv n s true (!b)) (toggled lt h.2)
  rw [show (1:Int)+↑(7:Nat)=8 by decide] at z
  exact ⟨receives r.1 r.2 lt,receives z.1 z.2 lt⟩

def Contact (x : Row) (t k d : Nat) (b : Bool) :=
  k+d≤t ∧ Chain (run x (t-(k+d))) k d b

private theorem given (p : Left (run x a) 0 (Motion.code (Motion.code output s) m))
    (h : Member (run x a) 0 n (via n m s b)) (lt : 7<n)
    (km : m.length=k) (ds : s.length=d) (time : a+k+d=t) :
    Contact x t k d b := by
  have q := link p h lt
  rw [km,ds] at q
  rw [Contact,show t-(k+d)=a by omega]
  exact ⟨by omega,q⟩

theorem quiet (h : Tap.Window x) (q : ¬alarm.fires (run x 19)) :
    Contact x 19 2 7 false := by
  have b : x 15=true := by
    cases k : x 15
    · exact (q (h.report.mpr k)).elim
    rfl
  have m := Tap.member h
  rw [b] at m
  have z : Left x 0 (Motion.code (Motion.code (Motion.code output end7) gapQ) start10) := h.left
  have p : Left (run x 10) 0 (Motion.code (Motion.code output end7) gapQ) ∧
      Member (run x 10) 0 15 (via 15 gapQ end7 false) :=
    z.execute (by decide : 0<15) (Motion.restrict m lo)
  exact given p.1 p.2 (by decide) rfl rfl (by decide)

private theorem initial (h : Ready x processor b) : Member x 0 14 (entry b) := by
  have e : Center.Reverse.word x 1 14 % 8192=Center.Reverse.word x 1 13 := by
    rw [show 8192=2^13 by decide]
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : r<13
    · rw [decide_eq_true lt,Bool.true_and,Center.word_bit _ _ lt,
        Center.word_bit _ _ (by omega)]
    rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (Center.Reverse.short _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [Member,Int.zero_add,entry,Center.Masks.repeat_bit,e,decide_eq_true
    (show Center.Reverse.word x 1 14<8192*2^1 from Center.Reverse.short _ _ _),Bool.true_and]
  exact h.data

theorem firing (h : Ready x processor b) (r : alarm.fires (run x 35)) :
    Contact x 35 1 11 true ∨ Contact x 35 2 11 true := by
  have z := h.left
  rw [←Station.fixed] at z
  have p : Left x 0 (Motion.code (Motion.code output end13) start22) := z
  have e : Left (run x 22) 0 (Motion.code output end13) ∧ Member (run x 22) 0 14 pass :=
    p.execute (by decide : 0<14) (Motion.restrict (initial h) (hi b))
  rcases either e.2 with bad|good
  · have c := e.1.execute (by decide : 0<14) (w:=mask 14 false false) bad
    have y := c.2
    have bit : (Center.Reverse.word (run x 35) (0+1) 14).testBit 0=run x 35 1 := by
      simpa using Center.word_bit (run x 35) (0+1) (show 0<14 by decide)
    rw [←run_add,show 22+end13.length=35 by rfl,Member,mask,if_neg (by decide),
      if_neg (by decide),Center.Masks.zeroes_bit (by decide) (Center.Reverse.short _ _ _),
      bit,(Compact.fires.mp r).2] at y
    contradiction
  rcases either good with a|a
  · right
    exact given (m:=gap2) (s:=end11) e.1 a (by decide) rfl rfl (by decide)
  left
  have q : Left (run x 22) 0
      (Motion.code (Motion.code (Motion.code output end11) gap1) gap1) := e.1
  have v : Left (run (run x 22) 1) 0 (Motion.code (Motion.code output end11) gap1) ∧
      Member (run (run x 22) 1) 0 14 (via 14 gap1 end11 true) :=
    q.execute (by decide) a
  rw [←run_add,show 22+1=23 by decide] at v
  exact given v.1 v.2 (by decide) rfl rfl (by decide)

end Rule30.Quad.Parity.Choice.Link
