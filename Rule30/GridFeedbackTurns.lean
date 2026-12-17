import Rule30.GridFeedbackRelay
import Rule30.GridFeedbackTransfer

/-!
Turn n starts at tick 49 + 2n. Its two new operands are physical
cells on the original orbit. A change at either of the next two
tape positions reaches its designated cell on that same turn.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input awake)
open Wire (Digits)
open Wire.Head (flip)

def tick (n : Nat) := 49+2*n
def turn (k : Key) (s : Input) (w : Digits) (n : Nat) :=
  run (install k s w) (tick n)

theorem next (k : Key) (s : Input) (w : Digits) (n : Nat) :
    turn k s w (n+1)=run (turn k s w n) 2 := by
  rw [turn,turn,show tick (n+1)=tick n+2 by unfold tick;omega,run_add]

theorem runs (k : Key) (s : Input) (w : Digits) (n : Nat) :
    let x := turn k s w n
    let y := turn k s w (n+1)
    let z := turn k s w (n+2)
    y 1=update x (x 1) (x 0) (x (-1)) ∧
    y 3=(x 1 ^^ left x) ∧
    reuse y=enable x (x 1) (x 0) ∧
    localUse y= !(x 1 ^^ left x) ∧
    run (install k s w) (tick (n+1)+1) 2=(y 1 ^^ (y 2 || (x 1 ^^ left x))) ∧
    z 1=(y (-1) ^^ (enable x (x 1) (x 0) && (y 1 ^^ !y 0))) := by
  let x := turn k s w n
  have e : run (install k s w) (tick (n+1)+1) 2=step (turn k s w (n+1)) 2 := rfl
  dsimp only
  rw [e,next k s w (n+1),next k s w n]
  refine ⟨register x,carried x,(reuse_test _).trans (control x),?_,?_,?_⟩
  · rw [local_test,carried]
  · rw [←carried]
    rfl
  exact (action x).2.2.2.2.2

theorem enters (k : Key) (s : Input) (w : Digits) (n i : Nat) :
    Rightmost (turn k s w n) (turn k s (flip w (2*n+i)) n) (-↑i) := by
  let word := Logic.tape relayCode 39 k s w
  have d : Wire.Head.differs word (Logic.tape relayCode 39 k s (flip w (2*n+i)))
      (40+2*n+i) := by
    rw [Logic.fresh,show 39+1+(2*n+i)=40+2*n+i by omega]
    exact Wire.Head.flipped _ _
  have g := Product.enters 0 (Logic.packet s) (t:=40+2*n) (k:=i) d
  unfold Product.view at g
  rw [show Wire.Stream.beginTime 0+(40+2*n)=tick n by
    rw [show Wire.Stream.beginTime 0=9 from rfl,tick];omega] at g
  exact g

theorem first_digit (k : Key) (s : Input) (w : Digits) (n : Nat) :
    let x := turn k s w n
    let y := turn k s w (n+1)
    let z := turn k s (flip w (2*n)) (n+1)
    (∀ j,1≤j → x j=turn k s (flip w (2*n)) n j) ∧
      y 3=z 3 ∧ y 2≠z 2 ∧ (reuse y ^^ reuse z)= !(x 1 ^^ left x) := by
  have d : Rightmost (turn k s w n) (turn k s (flip w (2*n)) n) 0 :=
    enters k s w n 0
  dsimp only
  rw [next,next]
  exact ⟨fun j l => d.2 _ (by omega),(toggle d).2⟩

theorem second_digit (k : Key) (s : Input) (w : Digits) (n : Nat) :
    let x := turn k s w n
    let y := turn k s w (n+1)
    let z := turn k s (flip w (2*n+1)) (n+1)
    (∀ j,0≤j → x j=turn k s (flip w (2*n+1)) n j) ∧
      y 1≠z 1 ∧ y 2=z 2 ∧ y 3=z 3 ∧ reuse y=reuse z := by
  have d : Rightmost (turn k s w n) (turn k s (flip w (2*n+1)) n) (-1) :=
    enters k s w n 1
  dsimp only
  rw [next,next]
  exact ⟨fun j l => d.2 _ (by omega),(target d).2⟩

end Rule30.Grid.Feedback
