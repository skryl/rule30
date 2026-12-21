import Rule30.GridRevisitMajoritySignedZeroMode
import Rule30.GridRevisitMajoritySignedZeroLayout

/-!
A signed program with a mode cell repeated under both polarities,
an independent operand, and any western tape. The ordinary initial
row can be blank on both sides and contains only literal inputs.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
open Field.Pair.Trio
open Script (center port)
open Layout (slots flag total)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def image (p : List Op) (u : Input) (a v : Bool) (s : Tape) :=
  Rec.concat (Script.image p u) (port p.length) (Rec.concat (input a v).testBit 4 s)
def board (p : List Op) (u : Input) (a v : Bool) (s : Tape) : Row :=
  view (RingScan.row (image p u a v s)) (-↑(center p.length))
def seed (p : List Op) (u : Input) (a v : Bool) :=
  Logic.init (stock p u (raw a v).testBit)
def answer (p : List Op) (u : Input) (j : Nat) := decide (2*j<total p u)
def turnTime (p : List Op) (j : Nat) := Script.date p.length+1+12*j
def atSlot (p : List Op) (u : Input) (a v : Bool) (s : Tape) (j : Nat) :=
  Rule30.run (board p u a v s) (turnTime p j)
def spot (j : Nat) : Int := 12*↑j-1
def modified (p : List Op) (a v : Bool) := v ^^ (a && digit p.length)

variable {p : List Op} {u : Input} {a v : Bool} {s x : Tape} {n i j : Nat}

theorem cutoff (p : List Op) (u : Input) (a v : Bool) (i : Int)
    (l : i< -↑(Script.date p.length)-3 ∨ ↑(center p.length)<i) : board p u a v Script.blank i=false := by
  have g := Script.size p.length
  rw [board,HiddenTile.Fir.view,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega)]
  rfl

theorem front (p : List Op) (u : Input) (a v : Bool) (s : Tape) (i : Int)
    (l : -↑(Script.date p.length)<i) : board p u a v s i=Script.row p u i := by
  have g := Script.size p.length
  rw [board,Script.row,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_pos (by omega)]

theorem literal (p : List Op) (u : Input) (a v : Bool) (s : Tape) (j : Fin p.length) :
    board p u a v s (Script.pin p j)=u j := by
  rw [front,Script.valueAt]
  have f := p[j.val].fits
  have g := j.isLt
  unfold Script.pin Script.date center
  omega

theorem rear (p : List Op) (u : Input) (a v : Bool) (s : Tape) (j : Nat) :
    board p u a v s (-↑(Script.date p.length)-↑j)=
      if j<4 then (input a v).testBit j else s (j-4) := by
  have g := Script.size p.length
  rw [board,HiddenTile.Fir.view,RingScan.row,if_neg (by omega),image,Rec.concat,if_neg (by omega),
    Rec.concat]
  rw [show (-(-↑(center p.length) + (-↑(Script.date p.length) - (↑j:Int)))).toNat - port p.length=j by omega]

theorem four (p : List Op) (u : Input) (a v : Bool) (s : Tape) :
    let x := board p u a v s
    let i := -↑(Script.date p.length)
    (x i,x (i-1),x (i-2),x (i-3))=(a,!a,a,v) := by
  have w k (l : k<4) := (rear p u a v s k).trans (if_pos l)
  dsimp only
  have z := w 0 (by decide)
  simp only [Int.natCast_zero,Int.sub_zero] at z
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  simp only [Int.natCast_one,show (↑(2:Nat):Int)=2 from rfl,show (↑(3:Nat):Int)=3 from rfl] at w1 w2 w3
  rw [z,w1,w2,w3]
  cases a <;> cases v <;> rfl

private theorem fixed (p : List Op) (u : Input) {w : Tape → Tape} (q : Logic.Prefix w n) :
    Logic.Prefix (fun s=>w (stock p u s)) (n+246*p.length) := by
  induction p generalizing n u w with
  | nil => exact q
  | cons o p ih =>
    rw [List.length_cons,show n+246*(p.length+1)=n+246+246*p.length by omega]
    exact ih (tailIn u) (q.thenDo (o.fixed (u 0)))

theorem safe (h : Safe p u 0) (a v : Bool) :
    Running (seed p u a v) (port p.length) (3+14*p.length+slots p u) (flag p u) ∧
    Window (seed p u a v) (port p.length) 4 (raw a v).testBit := by
  obtain ⟨d,e⟩ := Logic.initRun (stock p u (raw a v).testBit)
  obtain ⟨z,f⟩ := execute (p:=p) (n:=72) (c:=3) (k:=0) (by decide) d h e
  rw [Holds,show (2*(3+14*p.length)+value p u 0)/2=3+14*p.length+value p u 0/2 by omega,
    show bit (2*(3+14*p.length)+value p u 0)=bit (value p u 0) by unfold bit;rw [show
      (2*(3+14*p.length)+value p u 0)%2=value p u 0%2 by omega]] at z
  exact ⟨z,fun j _=>congrFun f j⟩

private theorem common (h : Safe p u 0) (a v : Bool) (s : Tape) :
    ∀i<port p.length+4,image p u a v s i=steps (seed p u a v) 8 i := by
  intro i l
  rw [image,Rec.concat]
  split
  · rename_i e
    rw [Script.image,Rec.concat,if_pos (by omega)]
    exact Machine.Fixed.tickSame ((fixed p u Logic.boot).same _ _) 8 i e
  obtain ⟨r,f⟩ := safe h a v
  rw [show 3+14*p.length+slots p u=1+(2+14*p.length+slots p u) by omega] at r
  have z := initial f (early r.pulses)
  rw [Rec.concat,if_pos (by omega),←z _ (by omega)]
  congr 1
  omega

theorem ray (h : Safe p u 0) (a v : Bool) (s : Tape) (t : Nat) (l : j<port p.length+4) :
    Rule30.run (board p u a v s) t (↑(center p.length)+↑t-↑j)=steps (seed p u a v) (8+t) j := by
  have y := congrFun (run_eq (image p u a v s) t) j
  rw [atTime,Cascade.frame,Machine.Fixed.tickSame (common h a v s) t j l,←steps_add] at y
  rw [board,view_run,HiddenTile.Fir.view,←y]
  congr 1
  omega

theorem issue (h : Safe p u 0) (a v : Bool) (s : Tape) (l : j≤slots p u) (k : Nat) (e : k<4) :
    atSlot p u a v s j (spot j+2-↑k)=
      (state a (answer p u j) (digit j) (data a (modified p a v) j)).testBit k := by
  obtain ⟨r,f⟩ := safe h a v
  have z := arrive (load f r.pulses.split.1) r.delay l k e
  have g := Script.size p.length
  rw [←steps_add,show 12*(3+14*p.length)+(12*j+6)=8+turnTime p j by unfold turnTime Script.date;omega,
      active,show (decide (j<slots p u) || flag p u)=answer p u j by
        rw [Bool.eq_iff_iff];unfold slots at *;simp [flag,answer,bit];omega] at z
  rw [atSlot,show spot j+2-↑k=(↑(center p.length):Int)+↑(turnTime p j)-↑(port p.length+k:Nat)
    by unfold spot turnTime;omega,ray h _ _ _ _ (by omega)]
  exact z

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
