import Rule30.GridFeedbackTurns

/-!
At the start of turn n, sites 2 and farther east do not depend on
the digit that caused the latest change at site 1. The new register
and its two fresh operands can therefore vary while these sites
remain fixed.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input)
open Wire (Digits)
open Product (Same)

theorem tape_prefix (k : Key) (s : Input) {w v : Digits} {i : Nat}
    (p : Same w v i) :
    Same (Logic.tape relayCode 39 k s w) (Logic.tape relayCode 39 k s v) (40+i) := by
  intro j h
  unfold Logic.tape
  split
  · rfl
  split
  · rfl
  exact p _ (by omega)

theorem same (k : Key) (s : Input) {w v : Digits} {i : Nat} (p : Same w v i) :
    ∀ j> -(49+↑i:Int),install k s w j=install k s v j := by
  intro j h
  apply Product.initial_prefix 0 (Logic.packet s) (tape_prefix k s p)
  rw [show Wire.Stream.beginTime 0=9 from rfl]
  omega

theorem east (k : Key) (s : Input) (n : Nat) {w v : Digits} {i : Nat}
    (p : Same w v i) (j : Int) (l : 2*↑n-↑i<j) :
    turn k s w n j=turn k s v n j := by
  apply light_cone
  intro r g _
  apply same _ _ p
  unfold tick at g
  omega

theorem literal (k : Key) (s : Input) (w : Digits) (i : Nat) :
    let j := -(49+↑i:Int)
    install k s w j=(Wire.Beat.clock 0 j ^^ w i) := by
  have e := Product.literal 0 (Logic.packet s) (Logic.tape relayCode 39 k s w) (40+i)
  dsimp only at e
  rw [show Wire.Stream.beginTime 0=9 from rfl,show -↑(9+(40+i):Nat)=-(49+↑i:Int) by omega,
    show Logic.tape relayCode 39 k s w (40+i)=w i by
      simp [Logic.tape,show ¬40+i=0 by omega,show ¬40+i≤39 by omega,
        show 40+i-39-1=i by omega]] at e
  exact e

theorem changes (k : Key) (s : Input) (n : Nat) {w v : Digits} {i : Nat}
    (p : Same w v i) :
    turn k s w n (2*↑n-↑i)=(w i ^^ v i ^^ turn k s v n (2*↑n-↑i)) := by
  have a := DelayWord.Ladder.toggle (same k s p) (tick n)
  rw [Ruler.frame,Ruler.frame,literal,literal,show -(49+↑i:Int)+↑(tick n)=
    2*↑n-↑i by unfold tick;omega] at a
  exact a.trans ((show ∀ a b c d : Bool,((a ^^ b) ^^ d ^^ (a ^^ c))=(b ^^ c ^^ d)
    by decide) _ _ _ _)

theorem restored (k : Key) (s : Input) (n : Nat) {w v : Digits}
    (p : Same w v (2*n-1)) :
    turn k s w n 1=turn k s v n 1 ↔ Same w v (2*n) := by
  constructor
  · intro f i h
    by_cases g : i<2*n-1
    · exact p _ g
    rw [show i=2*n-1 by omega]
    have a := changes k s n p
    rw [show (2*↑n-↑(2*n-1:Nat):Int)=1 by omega,f] at a
    exact (show ∀ a b c : Bool,c=(a ^^ b ^^ c) → a=b by decide) _ _ _ a
  intro g
  exact east k s n g _ (by omega)

theorem fixed (k : Key) (s : Input) (n : Nat) {w v : Digits}
    (p : Same w v (2*n-1)) :
    left (turn k s w n)=left (turn k s v n) ∧
      right (turn k s w n)=right (turn k s v n) ∧
      Logic.awake (turn k s w n)=Logic.awake (turn k s v n) := by
  have e (j : Int) (h : 2≤j) := east k s n p j (by omega)
  simp (disch := decide) only [left,right,Logic.awake,e,and_self]

theorem previous (k : Key) (s : Input) (w : Digits) {n : Nat} (h : n>0) :
    turn k s w n 1≠turn k s (Wire.Head.flip w (2*n-1)) n 1 := by
  have g := (Wire.Head.flipped w (2*n-1))
  intro eq
  exact g.1 (((restored k s n g.2).mp eq) _ (by omega))

end Rule30.Grid.Feedback
