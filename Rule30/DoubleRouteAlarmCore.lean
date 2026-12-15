import Rule30.DoubleRoute
import Rule30.DoubleTemporal

/-!
A fixed literal detector for a programmable comparison. Five alternating
successor cells force the previous value at their leftmost site. The
long alternating prefix therefore excludes the terminal ten-tick clock.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Rotor.Front.Pair.Compass
open Switch (Strip)

/-- The 65th bit of the word is zero. -/
def target : Nat := 0xdaaaaaaaaaaaaaaa

def detector : Detector :=
  ⟨0,List.ofFn (fun i : Fin 65 => target.testBit i.val),by simp⟩

theorem fires (x : Row) :
    detector.fires x ↔ ∀ i : Nat, i<65 → x i=target.testBit i := by
  have e : detector.pattern.length=65 := by simp [detector]
  have g (i : Fin detector.pattern.length) :
      detector.pattern.get i=target.testBit i.val := by revert i;decide +kernel
  constructor
  · intro h i hi
    have f := (h ⟨i,by omega⟩).trans (g _)
    simpa only [show detector.start=0 by rfl,Int.zero_add] using f
  intro h i
  rw [g,show detector.start=0 by rfl,Int.zero_add]
  exact h i.val (by omega)

theorem matches_word {x : Row} {v : Nat} (h : Strip x 0 v) :
    detector.fires x ↔ v%2^65=target := by
  have a (i : Nat) : x i=v.testBit i := by simpa only [Int.zero_add] using h i
  rw [fires]
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i<65
    · rw [decide_eq_true hi,Bool.true_and,← a,e i hi]
    rw [decide_eq_false hi,Bool.false_and,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show target<2^65 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro e i hi
  rw [a,← e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

private theorem five : ∀ a b c d e f g p : Bool,
    localRule a b c=p → localRule b c d=(!p) → localRule c d e=p →
    localRule d e f=(!p) → localRule e f g=p → b=p := by decide +kernel

private def Alternates (x : Row) (k : Nat) :=
  ∀ i : Nat, i<k → x i=decide (i%2=1)

private theorem back {x : Row} {k : Nat} (h : Alternates (step x) (k+4)) :
    Alternates x k := by
  intro i hi
  have f (j : Nat) (l : j≤4) :
      localRule (x (↑i+j-1)) (x (↑i+j)) (x (↑i+j+1))=decide ((i+j)%2=1) := by
    simpa only [step,Int.natCast_add] using h (i+j) (by omega)
  have a := f 0 (by decide)
  have b := f 1 (by decide)
  have c := f 2 (by decide)
  have d := f 3 (by decide)
  have e := f 4 (by decide)
  have odd (j : Nat) (l : j=1 ∨ j=3) :
      decide ((i+j)%2=1)=(!decide (i%2=1)) := by
    by_cases o : i%2=1 <;> simp [o] <;> omega
  rw [odd 1 (by decide)] at b
  rw [odd 3 (by decide)] at d
  rw [show (i+2)%2=i%2 by omega] at c
  rw [show (i+4)%2=i%2 by omega] at e
  simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero] at a
  rw [show (↑i:Int)+↑(1:Nat)-1=i by omega] at b
  rw [show (↑i:Int)+↑(2:Nat)-1=↑i+1 by omega] at c
  rw [show (↑i:Int)+↑(3:Nat)-1=↑i+2 by omega] at d
  rw [show (↑i:Int)+↑(4:Nat)-1=↑i+3 by omega] at e
  exact five _ _ _ _ _ _ _ _ a b c d e

/-- A match certifies the preceding 14 ticks were all low at site 0. -/
theorem dark {x : Row} {t : Nat} (h : detector.fires (run x t))
    (s : Nat) (a : s≤t) (b : t≤s+14) : run x s 0=false := by
  have lo : Alternates (run x t) 60 := by
    intro i hi
    exact ((fires _).mp h i (by omega)).trans
      ((show ∀ j : Fin 60, target.testBit j.val=decide (j.val%2=1) by decide) ⟨i,hi⟩)
  have e (n : Nat) (l : n≤14) (u : n≤t) : Alternates (run x (t-n)) (60-4*n) := by
    induction n with
    | zero => exact lo
    | succ n ih =>
      apply back
      rw [← run,show (t-(n+1)).succ=t-n by omega,show 60-4*(n+1)+4=60-4*n by omega]
      exact ih (by omega) (by omega)
  have f := e (t-s) (by omega) (by omega) 0 (by omega)
  rw [show t-(t-s)=s by omega] at f
  exact f

theorem silent_pair {v : Nat} (a : v.testBit 0=true) (b : v.testBit 1=true) (t : Nat) :
    ¬detector.fires (run (seed v) t) := by
  have r : Quick.Ready v := by simp [Quick.Ready,a,b]
  intro hit
  have l := dark hit (10*(t/10)) (by omega) (by omega)
  unfold seed at l
  rw [Switch.translate,Quick.Decade.full r,Quick.Decade.row,
    show (0:Int)+1=1+↑(0:Nat) by rfl,Quick.Decade.east] at l
  cases u : t/10 with
  | zero => rw [u,Quick.Decade.round,a] at l; contradiction
  | succ n => rw [u,Quick.Decade.round,
      (Quick.Decade.claim (Quick.Decade.stable r n)).2.1] at l; contradiction

theorem silent {v : Nat} (h : Four.Signed.alarm.fires (seed v)) (t : Nat) :
    ¬detector.fires (run (seed v) t) := by
  have f := (Four.Signed.alarm.iff _).mp h
  exact silent_pair ((seed.low v 0).symm.trans (f 0 (by decide)))
    ((seed.low v 1).symm.trans (f 1 (by decide))) t

end Rule30.Double.Route.Toffoli.Alarm
