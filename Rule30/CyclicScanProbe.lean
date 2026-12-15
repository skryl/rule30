import Rule30.CyclicScanColumnEnd

/-! Serial input and FIFO readout. The two generated letters of an
occupied slot are both seen at ordinary site −2. Six ticks after the
first read, the next generation is present at the output sites. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

/-- Last simultaneous refresh after the source input has passed. -/
def fresh (n : Nat) := 34*n+12

theorem generated (u v : Input) (r : Pair) :
    let w := u++r::v
    let d := fresh w.length
    let j := ray w.length u.length+↑d
    slot (run (board w) d) j r.1 r.1 ∧ slot (run (board w) d) (j-510) false r.2 :=
  slots u v r _ (by unfold fresh time;omega) (by unfold fresh;omega)

private theorem inputs (b : Bool) :
    (stamp b 0).testBit 179=b ∧ (stamp b 0).testBit 490=b := by
  cases b <;> decide +kernel

theorem oldHeads (u v : Input) (r : Pair) :
    let w := u++r::v
    let a := 34*u.length
    let j := ray w.length u.length
    run (board w) a (j+↑a+16)=r.1 ∧ run (board w) (a+17) (j+↑(a+17)-510+9)=r.2 := by
  have m := (ready u v r (34*u.length) 0 (by unfold time;omega) (by omega)).1
  have n := (ready u v r (34*u.length+17) 0 (by unfold time;omega) (by omega)).2
  exact ⟨(m 16 (by decide)).trans (inputs r.1).1,(n 9 (by decide)).trans (inputs r.2).2⟩

private theorem nextBits :
    (stamp true 1).testBit 157=true ∧ (stamp true 1).testBit 475=false := by
  decide +kernel

/-- Read the two letters at one stationary cell, six ticks apart.
Only occupied slots participate in this statement. -/
theorem heads (u v : Input) (r : Pair) :
    let w := u++r::v
    let t := time w.length u.length
    (r.1=true → run (board w) t (-2)=true ∧ run (board w) (t+6) (-2)=true) ∧
    (r.2=true → run (board w) (t+510) (-2)=false ∧ run (board w) (t+510+6) (-2)=false) := by
  let n := (u++r::v).length
  let t := time n u.length
  have h : t%17=12 := by unfold t time;omega
  have a := (pending u v r (t+6) 1 (by unfold t n;omega) (by omega)).1 157 (by decide)
  have b := (pending u v r (t+510+6) 1 (by unfold t n;omega) (by omega)).2 475 (by decide)
  rw [frame] at a b
  obtain ⟨g,k⟩ := arrival u v r
  constructor <;> intro p
  · rw [p] at a
    exact ⟨g.1.trans p, Eq.trans (congrArg _ (by unfold t n time east;omega))
      (a.trans nextBits.1)⟩
  rw [p] at b
  exact ⟨k.1,Eq.trans (congrArg _ (by unfold t n time east;omega)) (b.trans nextBits.2)⟩

def output (e : Bool) (x : Row) : List Bool :=
  if x 4 then [] else
    if e then [x 8,x 9,x 10,x 11] else [x 6,x 7,x 8,x 9]

theorem reaction.output {x : Row} {a : Bool} (h : reaction x a) (e : Bool) :
    Rule30.CyclicScan.output e x=if a then live e else [] := by
  rcases h with ⟨p,q⟩
  rw [Rule30.CyclicScan.output,p]
  cases a
  · rfl
  obtain ⟨a,b,c,d,f,g⟩ := q rfl
  rw [a,b,c,d,f,g];cases e <;> rfl

theorem routed (u v : Input) (r : Pair) (e : Bool) :
    let w := u++r::v
    let t := time w.length u.length
    output e (run (board w) (t+6))=result e r ∧
      output e (run (board w) (t+510+6))=[] :=
  ⟨(gate u v r).1.output e,(gate u v r).2.output e⟩

end Rule30.CyclicScan
