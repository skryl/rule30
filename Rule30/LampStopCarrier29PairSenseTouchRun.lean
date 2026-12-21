import Rule30.LampStopCarrier29PairSenseTouch

/-! The live control pin is exactly the old positive decision. Flipping it changes the full marker while preserving the suffix. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048


namespace Twist.Sense.Touch
open Rearm (West preload prep Machine)
variable {x : Row} {n t k : Nat} {b : Bool} {q : Carry} {s : RingScan.Tape}

def Band (x : Row) (n r : Nat) :=
  ∀i : Nat,i<258 → x (-↑(n+i:Nat))=r.testBit i

theorem Band.next {p : Nat} (s : Band x n p) (h : trit x n 0=q) :
    Band (frame x 1) n (rawTick q p) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,rawTick,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i<715),Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,s _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,s 0 (by decide)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        s (i+1) (by omega),s i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp



theorem stages (a : Shows x n (middle b)) (h : West x n=prep tail 258 rest s) (l : t≤4) :
    Band (frame x t) n (traceAt b t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    exact fun i l => Rearm.initial h i l
  | succ t ih =>
    rw [Ruler.add,traceAt]
    apply (ih (by omega)).next
    have e : t<(middle b).length := Nat.lt_of_lt_of_le l (valid b)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e

theorem before (a : Shows x n (middle b)) (h : West x n=prep tail 258 rest s) :
    Shows x (n+258) (rest.take 4) := by
  intro t l
  have r : t<4 := by simpa [rest,Rearm.carrier] using l
  have f := stages a h (Nat.le_of_lt r)
  have g := clocked b ⟨t,r⟩
  rw [List.getElem?_eq_getElem l,Option.getD] at g
  rw [Quad.Pulse.Beat.Toggle.trit,
    show (2-↑(n+258:Nat):Int)= -↑(n+256:Nat) by omega,
    show (1-↑(n+258:Nat):Int)= -↑(n+257:Nat) by omega,
    f _ (by decide),f _ (by decide)]
  exact g

def flip (x : Row) (n : Nat) (b : Bool) :=
  Quad.Pulse.Beat.Toggle.Meet.force (frame x 4) (n+3) (!b)

theorem retained (a : Shows x n (middle b)) :
    Shows (flip x n b) n ((middle b).drop 4) := by
  have e (r : Int) (h : -↑(n:Nat)+1≤r) : flip x n b r=frame x 4 r := by
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (4+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u


theorem shifted (a : Shows x n (middle b)) (h : West x n=prep tail 258 rest s) :
    West (flip x n b) n=prep (altered b) 258 (rest.drop 4) s := by
  have pre : West x (n+258)=preload (rest.take 4) (preload (rest.drop 4) s) := by
    rw [Rearm.farther h]
    have g (u v : Trace) (w : RingScan.Tape) :
        Repeat.unscan (u++v) w=Repeat.unscan v (Repeat.unscan u w) := by
      induction u generalizing w with
      | nil => rfl
      | cons i u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
    rw [preload,←List.take_append_drop 4 rest,List.reverse_append,g]
    simp only [List.take_append_drop]
    rfl
  have d := Rearm.release (by omega : 2≤n+258) (before a h) pre
  rw [show (rest.take 4).length=4 by rfl] at d
  funext i
  change flip x n b (-↑(n+i:Nat))=_
  rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,prep,Rec.concat]
  by_cases l : i<258
  · rw [if_pos l,altered,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_xor]
    have f := stages a h (Nat.le_refl 4)
    by_cases z : i=3
    · subst i
      rw [if_pos rfl,value]
      cases b <;> rfl
    rw [if_neg (by omega),f _ l]
    have e : (8:Nat).testBit i=false := by
      rw [show (8:Nat)=2^3 by rfl,Nat.testBit_two_pow]
      simp [z,Ne.symm z]
    rw [e,Bool.xor_false]
  rw [if_neg l,if_neg (by omega)]
  have e := congrFun d (i-258)
  change frame x 4 (-↑(n+258+(i-258):Nat))=_ at e
  rw [show n+258+(i-258)=n+i by omega] at e
  exact e

def override (x : Row) (n : Nat) (b : Bool) :=
  Quad.Pulse.Beat.Toggle.Meet.force (frame x 68) (n+97) (!b)

theorem active (h : Machine x n k (program s)) :
    frame x 68 (-↑(n+97:Nat))=decide (0<k) ∧
    Signal (frame (override x n (decide (0<k))) 190) (n+352) 0 0 (some (!decide (0<k))) ∧
    West (frame (override x n (decide (0<k))) 190) (n+352)=s := by
  obtain ⟨a,d⟩ := Rearm.section_run h.space (Rearm.inspect h.live) h.west (entry _)
  rw [show first.length=64 by rfl] at a d
  have i := stages a d (Nat.le_refl 4) 3 (by decide)
  rw [value,←Ruler.add] at i
  obtain ⟨c,v⟩ := Rearm.section_run (by omega) (retained a) (shifted a d) ⟨_,validate _⟩
  rw [show (rest.drop 4).length=190 by rfl,flip,←Ruler.add] at c v
  exact ⟨i,⟨rfl,by omega,by rw [Ruler.origin];exact c⟩,v⟩

end Twist.Sense.Touch

end Rule30.LampStop.Carrier29.Pair
