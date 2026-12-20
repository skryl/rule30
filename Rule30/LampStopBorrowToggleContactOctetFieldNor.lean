import Rule30.LampStopBorrowToggleContactOctetFieldProgram

/-!
One NOR on the first physical tick supplies the recurring control.
The two independent operands, polarity and old data each occupy one
literal site. Both exteriors are fixed when given a fixed western row.
Changing the generated control at any return redirects every later
update without altering the higher rays.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800

def cold := frame (source false) 12287
def seed := cold 9 || cold 10
def board (w : Row) (b u x y : Bool) : Row := fun r=>
  if r<0 then w r else if r=0 then b else if r=3 then u else if r=4 then x else
  if r=5 then y else if r=7 then !seed else if r=8 then seed else
  if r<9 then false else cold r

def answer (u x y : Bool) := u ^^ (x || y)
def entry (w : Row) (b u x y : Bool) := frame (board w b u x y) 1
def time (k : Nat) := 1+cycle*k

theorem raw (w : Row) (b u x y : Bool) :
    let z := board w b u x y
    z 0=b ∧ z 3=u ∧ z 4=x ∧ z 5=y ∧
    (∀b' u' x' y' r,r≠0 → r≠3 → r≠4 → r≠5 → z r=board w b' u' x' y' r) ∧
    (∀r,r<0 → z r=w r) ∧ ∀r,201≤r → z (r+20)=z r := by
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ l=>if_pos l,?_⟩
  · intro b' u' x' y' r a g h p
    simp only [board,if_neg a,if_neg g,if_neg h,if_neg p]
  have e (r : Int) (l : 9≤r) : board w b u x y r=cold r := by
    simp only [board,if_neg (show ¬r<0 by omega),if_neg (show r≠0 by omega),
      if_neg (show r≠3 by omega),if_neg (show r≠4 by omega),if_neg (show r≠5 by omega),
      if_neg (show r≠7 by omega),if_neg (show r≠8 by omega),if_neg (show ¬r<9 by omega)]
  intro r l
  rw [e _ (by omega),e _ (by omega)]
  exact stable (east false) 12287 _ l

theorem launchGate (w : Row) (b u x y : Bool) :
    Armed (entry w b u x y) (answer u x y) b := by
  let z := board w b u x y
  have e (r : Int) (l : 9≤r) : z r=cold r := by
    simp only [z,board,if_neg (show ¬r<0 by omega),if_neg (show r≠0 by omega),
      if_neg (show r≠3 by omega),if_neg (show r≠4 by omega),if_neg (show r≠5 by omega),
      if_neg (show r≠7 by omega),if_neg (show r≠8 by omega),if_neg (show ¬r<9 by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    change frame z 1 i=Endless.stock i
    rw [Ruler.same e _ _ l,cold,←Ruler.add,show 12287+1=12288*1 by rfl,
      reset _ _ _ l,source,if_neg (by omega)]
  · change frame z 1 6=true ∧ frame z 1 7=true ∧ frame z 1 8=false
    rw [HiddenTile.advance z,HiddenTile.advance z,HiddenTile.advance z,Ruler.origin]
    change localRule false (!seed) seed=true ∧
      localRule (!seed) seed (cold 9)=true ∧ localRule seed (cold 9) (cold 10)=false
    rw [seed]
    cases cold 9 <;> cases cold 10 <;> decide
  · change frame z 1 3=_
    rw [HiddenTile.advance,Ruler.origin]
    rfl
  change frame z 1 0=b
  rw [HiddenTile.advance,Ruler.origin]
  change localRule b false false=b
  cases b <;> rfl

theorem live (w : Row) (b u x y : Bool) (k : Nat) :
    let z := board w b u x y
    let a := answer u x y
    let f := frame z (time k)
    f 3=a ∧ f 0=(b ^^ (a && decide (k%2=1))) ∧
    (∀i,0<i → f i=entry w b u x y i) ∧
    (∀c n,let r := arm f c
          (∀j,j≠3 → r j=f j) ∧ frame r (cycle*n) 3=c ∧
            frame r (cycle*n) 0=(f 0 ^^ (c && decide (n%2=1)))) := by
  have p := launchGate w b u x y
  have q := p.next k
  dsimp only
  rw [time,Ruler.add]
  refine ⟨q.control,q.data,(p.ready.repeat k).2,?_⟩
  intro c n
  have g := p.steer k c n
  exact ⟨g.2.2.1,g.2.2.2.control,g.2.2.2.data⟩

theorem nor (w : Row) (b x y : Bool) (k : Nat) :
    let z := board w b true x y
    let t := time k
    Rule30.run z 1 4= !(x || y) ∧ Rule30.run z t (3+↑t)= !(x || y) ∧
      Rule30.run z t ↑t=(b ^^ (!(x || y) && decide (k%2=1))) := by
  have q := launchGate w b true x y
  have a := live w b true x y k
  have e : answer true x y= !(x || y) := by cases x <;> cases y <;> rfl
  refine ⟨q.control.trans e,a.1.trans e,?_⟩
  have v := a.2.1
  rw [Ruler.frame,Int.zero_add,e] at v
  exact v

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
