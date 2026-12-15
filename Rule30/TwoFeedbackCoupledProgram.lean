import Rule30.TwoFeedbackCoupled

/-!
Two ordinary unbounded counters. Test X first, spend its two credits
if present, and decrement the remaining high part once. The subsequent
Y zero exit toggles the choice of X credits for the next pass.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Quad.Station Recurrent Wall

inductive PC where
  | openX | charged | second | last | testY | chargedY
  | raiseBoth | raiseY | pay | pay2 | check | sink | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .openX => .decX .testY .check
  | .charged => .decX .second .sink
  | .second => .decX .last .sink
  | .last => .decX .chargedY .sink
  | .testY => .decY .openX .raiseBoth
  | .chargedY => .decY .pay .raiseY
  | .raiseBoth => .incY .pay
  | .raiseY => .incY .openX
  | .pay => .incX .pay2
  | .pay2 => .incX .charged
  | .check => .decY .sink .stop
  | .sink => .decY .sink .sink
  | .stop => .halt

def source (x y : Nat) : Config PC := ⟨.openX,x,y⟩

def state (n h : Nat) (l : Level) : Config PC :=
  ⟨if high l then .charged else .openX,X n l,Y h l⟩

def starts (b : Bool) : PC := if b then .chargedY else .testY

def trial (b : Bool) : Nat := if b then 92 else 90

inductive View : Config PC → Row → Prop where
  | launch {r n h l d} (a : Live r n h l d) :
      View (state n h l) (board r n h d)
  | trim {r n h l d} (a : Live r n h l d) (v : high l=true) :
      View ⟨.second,n+1,Y h l⟩ (run (board r n h d) 90)
  | last {r n h l d} (a : Live r n h l d) (v : high l=true) :
      View ⟨.last,n,Y h l⟩ (run (board r n h d) 91)
  | test {r n h l d} (a : Live r (n+1) h l d) :
      View ⟨starts (high l),n,Y h l⟩ (run (board r (n+1) h d) (trial (high l)))
  | give {r n h l d} (a : Live r (n+1) h l d) (v : Y h l=0) :
      View ⟨if high l then .raiseY else .raiseBoth,n,0⟩ (run (board r (n+1) h d) 201)
  | pay {r n h l d} (a : Live r (n+1) h l d) (v : high (out h l false)=true) :
      View ⟨.pay,n,consume (Y h l)⟩ (run (board r (n+1) h d) 202)
  | pay2 {r n h l d} (a : Live r (n+1) h l d) (v : high (out h l false)=true) :
      View ⟨.pay2,n+1,consume (Y h l)⟩ (run (board r (n+1) h d) 203)
  | check {r h l d} (a : Live r 0 h l d) (v : high l=false) :
      View ⟨.check,0,Y h l⟩ (run (board r 0 h d) 90)
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u
  | stop {r d} (a : Live r 0 0 0 d) : View ⟨.stop,0,0⟩ (run (board r 0 0 d) 96)

theorem launch_next {r : Row} {n h d : Nat} {l : Level} (a : Live r (n+1) h l d) :
    View ⟨if high (out h l false) then .charged else .openX,X n (out h l false),consume (Y h l)⟩
      (run (board r (n+1) h d) 546) := by
  rw [lap,← (write h l a.ready.valid false).1]
  exact .launch a.next

theorem mute {r : Row} {h d : Nat} {l : Level} (a : Live r 0 h l d)
    (v : high l=true ∨ Y h l≠0) (i : Nat) : ¬detector.fires (run (board r 0 h d) i) := by
  intro f
  have p := ((a.alarm i).mp f).2
  rw [Quad.follow,Quad.amount] at p
  have y : h=0 := by omega
  have z : l=0 := Fin.ext (by show l.val=0;omega)
  subst h l
  exact absurd v (by decide)

theorem early {r : Row} {n h d : Nat} {l : Level} (a : Live r n h l d)
    {i j : Nat} (b : i+j≤546) : ¬detector.fires (run (run (board r n h d) i) j) := by
  rw [← run_add]
  exact a.early (by unfold cells;omega)

end Rule30.Two.Feedback.Coupled
