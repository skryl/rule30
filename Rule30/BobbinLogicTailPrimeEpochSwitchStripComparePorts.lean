import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLoop

/-! Two data ports at each timer state. In the next tick the first
port selects between the western nonzero test and the receiver's
data bit. The second port can conditionally complement that bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Loop

def pattern (u r d : Bool) : Bool × Bool × Bool × Bool :=
  (if r then !u else u && !d, u ^^ r, r || d, false)

private theorem positive (a b : Nat) (d : Bool) (v : Word) (l : 0<a) (r : 0<b) :
    block (Rule30.run (input a b true d v) 8)=(false,false,true,false) := by
  have g := approaching a b true d v 1 (by unfold distance;omega)
  rw [units,show 3*(distance a b-1)=2*(6*a)+(6*b-4+1) by unfold distance;omega] at g
  have t := corridor true (6*a) (6*b-4+1) (register true (result true d 1)++store true d v 1)
  rw [show (6*a==0)=false by simp;omega] at t
  generalize signal true _=w at g t
  let x := Rule30.run (input a b true d v) 8
  have c (j : Nat) : x (8+↑j)=atBit (w.drop (8*(6*a))) j := by
    rw [show x=Rule30.run (input a b true d v) (8*1) by rfl,bit_drop,
      show (8:Int)+↑j= -48*↑a+8*↑(1:Nat)+↑(8*(6*a)+j:Nat) by omega,g]
  rw [t] at c
  change block x=_
  rw [block,show x 8=false from c 0,show x 9=false from c 1,
    show x 10=true from c 2,show x 11=false from c 3]

private theorem original (a b : Nat) (d : Bool) (v : Word) :
    block (Rule30.run (input a b true d v) 8)=
      pattern (decide (0<a)) (decide (0<b)) d := by
  cases a with
  | zero =>
    have g := route 0 b true d v
    rw [show visit 0 b=0 by unfold visit;omega] at g
    cases b <;> simpa [pattern] using g
  | succ a =>
    cases b with
    | zero =>
      have g := route (a+1) 0 true d v
      rw [show visit (a+1) 0=0 by unfold visit;omega] at g
      simpa [pattern] using g
    | succ b => simpa [pattern] using positive (a+1) (b+1) d v (Nat.succ_pos _) (Nat.succ_pos _)

theorem words {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v) :
    block (Rule30.run x 8)=pattern (p x) (q x) d := by
  rw [(tests h).1,(tests h).2,←original a b d v,block,block,
    cone h 8 8 (by omega),cone h 8 9 (by omega),cone h 8 10 (by omega),cone h 8 11 (by omega)]

def write (x : Row) := (Rule30.run x 9 9,Rule30.run x 9 10)

def selected (u r d : Bool) := if r then (u,u) else (d,d ^^ u)

private theorem gates {x : Row} {u r d : Bool} (h : block x=pattern u r d) :
    (Rule30.step x 9,Rule30.step x 10)=selected u r d := by
  have f : (Rule30.step x 9,Rule30.step x 10)=
      (localRule (block x).1 (block x).2.1 (block x).2.2.1,
       localRule (block x).2.1 (block x).2.2.1 (block x).2.2.2) := rfl
  rw [f,h]
  cases u <;> cases r <;> cases d <;> rfl

theorem outputs {x : Row} {a b : Nat} {d : Bool} {v : Word} (h : ready x a b d v) :
    Rule30.run x 8 9=(p x ^^ q x) ∧ Rule30.run x 8 10=(q x || d) ∧
      write x=selected (p x) (q x) d := by
  have g := words h
  exact ⟨congrArg (fun z => z.2.1) g,congrArg (fun z => z.2.2.1) g,gates g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Loop
