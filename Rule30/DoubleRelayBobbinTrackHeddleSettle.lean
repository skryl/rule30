import Rule30.DoubleRelayBobbinTrackHeddleLink
/-! The sampled register has a finite transient. After the seventh return
an asserted bit can never become low at a later return. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Center.Reverse (word short)
open Center.Masks (full zeroes pre pre_step full_bit zeroes_bit)
set_option Elab.async false

/-- Keep sites 1 to 16. At offset ten the two possible western
inputs are distinguished by the low bit of the window itself. -/
def high (k : Nat) := full 16 ^^^ zeroes 16 k

def pullOne (j a : Nat) :=
  if j=10 then
    (zeroes 16 0 &&& pre 16 true a) ||| (high 0 &&& pre 16 false a)
  else pre 16 (decide (0<j ∧ j<8)) a

def pull : Nat → Nat → Nat
  | 0, a => a
  | t+1, a => pull t (pullOne (t%11) a)

/-- A low is permitted unconditionally. A high must survive one turn. -/
def guard := zeroes 16 1 ||| pull 11 (high 1)

/-- Complete register (12 samples including the next return) and
incoming wire (11 samples, while low) viewed least bit first. -/
inductive Stage where
  | wait | rise | held
  deriving DecidableEq

def reg : Stage → Nat
  | .wait => 0x3c8
  | .rise => 0x888
  | .held => 0xbfd

def wire : Stage → Nat
  | .wait => 0x54f
  | .rise => 0x4ef
  | .held => 0

def wanted (k : Nat) (v : Bool) := if v then high k else zeroes 16 k

def fits (s : Stage) (t : Nat) :=
  wanted 1 ((reg s).testBit t) &&&
   (if s=.held ∨ t=11 then full 16 else wanted 2 ((wire s).testBit t))

def windows (s : Stage) : Nat → Nat → Nat
  | _, 0 => full 16
  | t, n+1 => fits s t &&& pullOne (t%11) (windows s (t+1) n)

/-- At a low return the future decision is already present at two
separate eastern sites. Veto tests cover the actual single-site edits. -/
def choice : Stage → Nat
  | .wait => zeroes 16 3 ||| high 7
  | .rise =>
    let veto := pull 11 (zeroes 16 1)
    (high 3 &&& zeroes 16 7) &&& ((veto <<< 8) &&& (veto >>> 128))
  | .held => full 16

def opening (s : Stage) := choice s &&& windows s 0 12

def views := opening .wait ||| opening .rise ||| opening .held

def both := guard &&& pull 11 views

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
private theorem checked : (high 0 &&& pull 77 both) = high 0 := by
  decide +kernel

variable {x : Row} {i a t : Nat}

private theorem driver (h : On x i) (l : i<11) :
    x 0 = if i=10 then !x 1 else decide (0<i ∧ i<8) := by
  have f : ∀ j : Fin 11, ∀ z : Fin 64, (mask j.val).testBit z.val=true →
      z.val.testBit 0=(if j.val=10 then !z.val.testBit 1 else decide (0<j.val ∧ j.val<8)) := by
    decide +kernel
  have e := f ⟨i,l⟩ ⟨word x 0 6, short ..⟩ h.tape
  dsimp only at e
  rw [Center.word_bit _ _ (by decide), Center.word_bit _ _ (by decide)] at e
  exact e

theorem high_bit (k : Nat) (h : k<16) (y : Row) :
    (high k).testBit (word y 1 16)=y (1+↑k) := by
  rw [high,Nat.testBit_xor,full_bit,decide_eq_true (short ..),
    zeroes_bit h (short ..),Center.word_bit _ _ h]
  cases y (1+↑k) <;> rfl

theorem one (h : On x i) (l : i<11)
    (g : (pullOne i a).testBit (word x 1 16)=true) :
    a.testBit (word (Rule30.step x) 1 16)=true := by
  apply pre_step x 0
  rw [driver h l]
  by_cases hi : i=10
  · rw [pullOne,if_pos hi,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
      zeroes_bit (by decide) (short ..),Center.word_bit _ _ (by decide),
      high_bit _ (by decide),Int.natCast_zero,Int.add_zero] at g
    rw [if_pos hi]
    cases b : x 1 <;> simpa [b] using g
  rw [pullOne,if_neg hi] at g
  rw [if_neg hi]
  exact g

theorem through (h : Ready x)
    (g : (pull t a).testBit (word x 1 16)=true) :
    a.testBit (word (run x t) 1 16)=true := by
  induction t generalizing a with
  | zero => exact g
  | succ t ih => exact one (h.always t) (by omega) (ih g)

theorem opened (h : Ready x) : guard.testBit (word (run x 77) 1 16)=true ∧
    views.testBit (word (run x 88) 1 16)=true := by
  have b := congrArg (fun m => Nat.testBit m (word x 1 16)) checked
  dsimp only at b
  rw [Nat.testBit_and,high_bit _ (by decide),Int.natCast_zero,Int.add_zero,
    h.2.2.2,Bool.true_and] at b
  have q := through h b
  rw [both,Nat.testBit_and,Bool.and_eq_true] at q
  refine ⟨q.1,?_⟩
  rw [show 88=77+11 by decide,run_add]
  exact through (x:=run x 77) (h.returning 7) q.2

/-- Seven settling rounds suffice, with any unread continuation. -/
theorem settle (h : Ready x) (v : run x 77 2=true) :
    run x 88 2=true := by
  have q := (opened h).1
  rw [guard,Nat.testBit_or,zeroes_bit (by decide) (short ..),
    Center.word_bit _ _ (by decide),show (1+(↑(1:Nat):Int))=2 by decide,
    v,Bool.not_true,Bool.false_or] at q
  have g : Ready (run x 77) := h.returning 7
  have r := through g q
  rw [high_bit _ (by decide),←run_add] at r
  exact r

/-- The all-tick reader reports only a (possibly empty) low prefix
and a (possibly empty) high suffix among the returns after round six. -/
theorem latch (h : Ready x) {m n : Nat} (l : 7≤m) (u : m≤n)
    (v : run x (11*m) 2=true) : run x (11*n) 2=true := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
  induction d with
  | zero => exact v
  | succ d ih =>
    let n := m+d
    have k : m≤n := Nat.le_add_right m d
    have e := settle (h.returning (n-7)) (by rw [←run_add,show 11*(n-7)+77=11*n by omega];exact ih k)
    rw [←run_add,show 11*(n-7)+88=11*(n+1) by omega] at e
    exact e

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
