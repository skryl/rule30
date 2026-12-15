import Rule30.TwoFeedbackAlarm

/-!
A 44-turn variant with one unbounded counter and a live Y in {0,1}.
The left tape is independent of Y. At each launch, a literal Rule 30
gate computes Y=0 and that exact output is the next stored Y. Either
outcome returns to the same packet layout after exactly 572 ticks.
-/
namespace Rule30.Two.Feedback.Parity
open Recurrent Recurrent.Line Packet Routing.Op Wall

def Ready (r : Row) (x : Nat) (b : Bool) := At r (Line.clock (44*x) stripe) (packet b)

def board (r : Row) (x : Nat) := place r (44*x)

def center (x : Nat) : Int := 264*x

def back (r : Row) (e : Bool) : Row := fun i => run (Far.emit r e) 568 (i-264)

/-- The diagnostic edit is at the same physical site as the gate
in the ordinary run, regardless of distance from the detector. -/
def decideAt (r : Row) (x : Nat) (e : Bool) := board (Far.emit r e) x

theorem place_board (r : Row) (x : Nat) (i : Int) (t : Nat) :
    run (board r x) t (center x+i) = run r t i := by
  unfold board place center
  rw [translate,show 264*(x:Int)+i-6*↑(44*x:Nat)=i by omega]

theorem actual (r : Row) (x : Nat) : decideAt r x false=run (board r x) 4 := by
  funext i
  unfold decideAt board place
  rw [translate]
  rfl

theorem altered (r : Row) (x : Nat) (i : Int) :
    decideAt r x true i≠decideAt r x false i ↔ i=center x+72 := by
  simp only [decideAt,board,place,Far.emit,probe,if_neg (by decide : ¬false=true),if_pos rfl]
  rw [if_pos True.intro,toggle_one,center]
  omega

theorem returned (r : Row) (x : Nat) (e : Bool) :
    run (decideAt r (x+1) e) 568=board (back r e) x := by
  funext i
  unfold decideAt board place back
  rw [translate]
  congr 1
  omega

theorem lap (r : Row) (x : Nat) : run (board r (x+1)) 572=board (back r false) x := by
  rw [show (572:Nat)=4+568 by decide,run_add,← actual,returned]

variable {r : Row} {x : Nat} {b : Bool}

theorem Ready.taps (a : Ready r x b) :
    r (-3)=decide (x=0) ∧ r 82=b ∧
    read (run r 3) 71=(true,false,b) ∧ run r 4 72=(!b) := by
  have z := At.output (g:=!b) a
  rw [Bool.not_not] at z
  have d : (word (packet b)).testBit 82=b := by cases b <;> decide
  refine ⟨?_,(a.data 82 (by decide)).symm.trans d,z⟩
  cases x with
  | zero => exact a.base (-3) (by decide)
  | succ x =>
    have f : Has r (-19) 19 280326 := by
      have g := a.base
      rw [show 44*(x+1)=44*x+43+1 by omega,Line.clock] at g
      exact (readied safe g).1
    exact (f 16 (by decide)).symm

theorem Ready.test (a : Ready r x b) :
    board r x (center x-3)=decide (x=0) ∧ board r x (center x+82)=b ∧
    run (board r x) 3 (center x+73)=b ∧ run (board r x) 4 (center x+72)=(!b) := by
  have ⟨i,j,p,q⟩ := a.taps
  rw [Recurrent.read,Prod.mk.injEq,Prod.mk.injEq] at p
  exact ⟨(place_board r x (-3) 0).trans i,(place_board r x 82 0).trans j,
    (place_board r x 73 3).trans p.2.2,(place_board r x 72 4).trans q⟩

theorem Ready.feedback (a : Ready r (x+1) b) (e : Bool) :
    Ready (back r e) x ((!b) ^^ e) := by
  have h : Setup r (Line.clock 4 (Line.clock (44*x) stripe)) (false,true) (!b) := by
    unfold Ready at a
    rw [show 44*(x+1)=40+(4+44*x) by omega,clock_add,clock_add] at a
    exact a
  have w := At.skip (h.write e)
  have p : advance (signal (choose (false,true) ((!b) ^^ e))) 4=packet ((!b) ^^ e) := by
    cases b <;> cases e <;> decide
  rw [p] at w
  have f : frame (fun i => run (Far.emit r e) 516 (i-240)) 4=back r e := by
    funext i
    unfold frame back
    rw [translate,← run_add]
    congr 1
    omega
  rwa [f] at w

theorem Ready.next (a : Ready r (x+1) b) : Ready (back r false) x (!b) := by
  simpa only [Bool.xor_false] using a.feedback false

theorem Ready.wire (a : Ready r (x+1) b) (e : Bool) :
    run (decideAt r (x+1) e) 568 (center x+82)=decideAt r (x+1) e (center (x+1)+72) := by
  rw [returned,(a.feedback e).test.2.1]
  have v := place_board (Far.emit r e) (x+1) 72 0
  change decideAt r (x+1) e (center (x+1)+72)=Far.emit r e 72 at v
  rw [v]
  cases e
  · rw [Bool.xor_false]
    exact a.taps.2.2.2.symm
  · rw [Far.emit,if_pos rfl,edit_output]
    change ((!b) ^^ true)=(!run r 4 72)
    rw [a.taps.2.2.2,Bool.xor_true]

theorem Ready.early (a : Ready r (x+1) b) {t : Nat} (l : t<572) :
    ¬detector.fires (run (board r (x+1)) t) := aligned a.base (by omega)

theorem Ready.edited_early (a : Ready r (x+1) b) (e : Bool) {t : Nat} (l : t<568) :
    ¬detector.fires (run (decideAt r (x+1) e) t) := by
  let k := 44*x+43
  have ka : 44*(x+1)=k+1 := by unfold k;omega
  have p := a.base
  rw [ka,Line.clock] at p
  have unchanged (j : Int) (u : j<72) : Far.emit r e j=run r 4 j := by
    cases e
    · rfl
    · exact if_neg (show j≠72 by omega)
  by_cases small : t<9
  · intro f
    apply quiet a.base (show 4+t<13*(44*(x+1)) by omega)
    intro i lo hi
    let m : Int := 6*↑(44*(x+1):Nat)
    have g := seen f (i+m) (by unfold m;omega) (by unfold m;omega)
    unfold decideAt board place at g
    rw [translate,show i+m-6*↑(44*(x+1):Nat)=i by unfold m;omega] at g
    have j : run (Far.emit r e) t i=run (run r 4) t i := by
      apply light_cone
      intro s _ u
      exact unchanged _ (by omega)
    rw [run_add,← j,g]
    unfold stripe m
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  have h : LeftEq (fun i => run (Far.emit r e) 9 (i-6)) (Line.clock k stripe) := by
    intro i hi
    have v := (readied safe p).2 i hi
    change run r 13 (i+13-19)=_ at v
    rw [← v,show i+13-19=i-6 by omega,show (13:Nat)=4+9 by decide,run_add]
    apply light_cone
    intro j _ u
    exact unchanged j (by omega)
  have z : run (decideAt r (x+1) e) 9=place (fun i => run (Far.emit r e) 9 (i-6)) k := by
    funext i
    unfold decideAt board place
    rw [translate]
    congr 1
    omega
  rw [show t=9+(t-9) by omega,run_add,z]
  exact aligned h (by unfold k;omega)

end Rule30.Two.Feedback.Parity
