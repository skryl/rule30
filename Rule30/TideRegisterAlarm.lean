import Rule30.TideRegisterReceive

/-! A literal seven-bit request at any late phase-11 visit and
a diagnostic one-cell trigger on the unmodified live input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
variable {p : Plan}
open Rule30.TideKernel.Watch (goal)

/-- Observe the live row through time t-1, followed by the free
Rule 30 orbit of the supplied contact row starting at time t. -/
def join (p : Plan) (t : Nat) (x : Row) (n : Nat) :=
  if n<t then sensor (row true) p n else run x (n-t) 6

theorem report (h : Safe p) (l : 374≤t) (e : t%22=11)
    (g : ∀i : Int,i<33 → x i=tape p t i) (q : port x=message) :
    First (join p t x) (t+101) := by
  obtain ⟨v,w⟩ := localFrame h l e g q
  apply contact (by omega) (by omega)
  · intro n d
    unfold join
    split
    · exact still h n
    rw [receive v w (by omega),goal,if_neg (by omega),tone,tone,
      show (11+(n-t))%22=n%22 by omega]
  rw [join,if_neg (by omega),show t+101-t=101 by omega,receive v w (by decide)]
  rfl

def signal (x : Row) : Row := fun i =>
  if 33≤i ∧ i<40 then message.testBit (i-33).toNat else x i

theorem payload (x : Row) : port (signal x)=message := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<7
  · rw [port,Center.word_bit _ _ l,signal,if_pos (by omega),
      show (33+↑i-(33:Int)).toNat=i by omega]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [port,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : message<2^7) d)]

theorem anytime (data : Nat → Bool) (n : Nat) :
    First (join (feed data) (385+22*n) (signal (tape (feed data) (385+22*n)))) (486+22*n) := by
  rw [show 486+22*n=385+22*n+101 by omega]
  apply report (feedSafe data) (by omega) (by omega) _ (payload _)
  intro i l;rw [signal,if_neg (by omega)]

theorem single (h : Safe p) (l : 374≤t) (e : t%22=11)
    (a : port (tape p t)=85) :
    First (join p t (flip (tape p t) (some 27))) (t+101) := by
  apply report h l e
  · intro i m;rw [flip];dsimp only;rw [if_neg (by omega)]
  have q : ∀j : Fin 7,
      (if j.val=0 then !(85:Nat).testBit j.val else (85:Nat).testBit j.val)=
        message.testBit j.val := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases m : i<7
  · have b : (if i=0 then !(85:Nat).testBit i else (85:Nat).testBit i)=message.testBit i :=
      q ⟨i,m⟩
    rw [←a,port,Center.word_bit _ _ m] at b
    rw [port,Center.word_bit _ _ m,flip,←b]
    dsimp only
    by_cases z : i=0
    · rw [if_pos (by omega),if_pos z]
    rw [if_neg (by omega),if_neg z]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt m)
  rw [port,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : message<2^7) d)]

theorem untouched : Safe (plan false false false) := by
  intro n i e;rw [inactive] at e;contradiction

set_option maxHeartbeats 8000000 in
theorem openAt : port (run (row true) 803)=85 := by
  have q := packedAt untouched 803
  unfold tape at q
  rw [natural _ _ inactive] at q
  rw [port,fromTape q]
  decide +kernel

theorem actual : First (join (plan false false false) 803
    (flip (run (row true) 803) (some 27))) 904 := by
  have e : tape (plan false false false) 803=run (row true) 803 :=
    natural _ _ inactive _
  rw [←e]
  exact single untouched (by decide) (by decide) (by rw [e];exact openAt)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
