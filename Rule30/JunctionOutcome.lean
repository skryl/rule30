import Rule30.JunctionMeet

/-!
Two isolated defects and no compiled commands. The first report at
sites −1 to 7 compares k and n. Four more ticks put the equality flag
at site 3, by the local rule alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler

variable {x y : Row} {n k t : Nat} {a : Fin 3}

theorem predict {w m : Nat} {j : Int} (h : Fits y j (2*m+1) w) :
    frame y m j=(evolve w m).testBit 0 := by
  induction m generalizing y w with
  | zero =>
    rw [origin,evolve]
    simpa using h 0 (by decide)
  | succ m ih =>
    rw [show m+1=1+m by omega,add,show 1+m=m+1 by omega,evolve]
    apply ih
    intro i hi
    rw [tick,E_bit,show j+↑i+1=j+↑(i+1:Nat) by omega,
      show j+↑i+2=j+↑(i+2:Nat) by omega,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem report.output (h : report y a) :
    run y 4 3=decide (a=1) := by
  have test (s : Fin 3) : (evolve (code s) 4).testBit 0=decide (s=1) := by
    decide +revert +kernel
  exact (predict (y:=y) (j:= -1) (w:=code a) (m:=4)
    (fun i hi => h ⟨i,hi⟩)).trans (test a)

theorem compare (h : Lane .left y 0 (606*n)) (d : Rightmost x y (leftSite k)) :
    let s := time k n
    (∀ t<s, ¬stop (run x t)) ∧
    (∀ i, report (run x s) i ↔ i=verdict k n) ∧
    run x (s+4) 3=decide (k=n) := by
  have f := first h d
  refine ⟨f.1,fun i => ⟨fun hi => hi.unique f.2,?_⟩,?_⟩
  · rintro rfl
    exact f.2
  dsimp only
  rw [run_add,f.2.output]
  by_cases lt : k<n
  · rw [verdict,if_pos lt,decide_eq_false (show k≠n by omega)]
    rfl
  by_cases eq : k=n
  · rw [verdict,if_neg lt,if_pos eq,decide_eq_true eq]
    rfl
  rw [verdict,if_neg lt,if_neg eq,decide_eq_false eq]
  rfl

def westRow (n : Nat) : Row := fun j =>
  if 606*n≤j ∧ j<606*n+31 then
    (payload .left).testBit (j-606*n).toNat
  else stock 0 j

def input (k n : Nat) : Row := fun j =>
  if j=leftSite k then !westRow n j else westRow n j

theorem prepared (n : Nat) : Lane .left (westRow n) 0 (606*n) := by
  have entry (i : Nat) (hi : i<31) :
      westRow n (606*n+i)=(payload .left).testBit i := by
    rw [westRow,if_pos (by omega),show ((606:Int)*n+i-606*n).toNat=i by omega]
  have w : LowEq (payload .left) Form.left.word 25 := by decide +kernel
  have z : LowEq (payload .left >>> 25) (Form.left.group.word 0) 6 := by decide +kernel
  refine ⟨?_,⟨fun i hi => (entry _ (by change i<25 at hi; omega)).trans (w.read _ hi),
    ⟨0,by decide,?_⟩⟩,?_⟩
  · change (95+606*(n:Int)+11*↑(0:Nat))%101=95
    omega
  · intro i hi
    change i<6 at hi
    change westRow n (606*n+↑(25:Nat)+i)=_
    rw [show (606:Int)*n+↑(25:Nat)+i=606*n+↑(25+i:Nat) by omega,
        entry _ (by omega),← z.read _ hi,Nat.testBit_shiftRight]
  · intro j lo
    simp [westRow,show ¬606*(n:Int)≤j by omega]

theorem flipped (k n : Nat) : Rightmost (input k n) (westRow n) (leftSite k) := by
  constructor
  · simp [input]
  · intro j hi
    rw [input,if_neg (by omega)]

theorem tails (k n : Nat) (j : Int) (away : j≠leftSite k)
    (out : j<606*n ∨ 606*n+31≤j) : input k n j=stock 0 j := by
  rw [input,if_neg away,westRow,if_neg (by omega)]

theorem junction (k n : Nat) :
    let x := input k n
    let s := 4141*min k n
    (∀ t<s, ¬stop (run x t)) ∧
    (∀ i, report (run x s) i ↔ i=verdict k n) ∧
    run x (s+4) 3=decide (k=n) :=
  compare (prepared n) (flipped k n)

end Rule30.Rotor.Front.Pair.Compass.Junction
