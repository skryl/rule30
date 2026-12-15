import Rule30.DoubleTapeMemory

/-! Two extra rays connect the same gate to an accumulator. Each
positive transfer complements the accumulator. The zero-dependent
Toffoli result feeds directly into this cell on the following tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

private abbrev Word := Bool × Bool × Bool × Bool

private def clockStep (t : Nat) (w : Word) : Word :=
  let (s,u,p,q) := w
  let a := !stock (820+t) (-1)
  (s ^^ (u || p),u ^^ (p || q),p ^^ (q || a),q ^^ (a || stock (820+t) 0))

private def trace (w : Word) : Nat → Word
  | 0 => w
  | t+1 => clockStep t (trace w t)

private def device (p s : Bool) : Word := (s,!p,p,false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem small (p s : Bool) :
    trace (device p s) 404=device p (!s) ∧
    trace (device p s) 254=(s,p,p,true) := by
  cases p <;> cases s <;> decide

private theorem jump (p s : Bool) (n : Nat) :
    trace (device p s) (404+n)=trace (device p (!s)) n := by
  induction n with
  | zero => exact (small p s).1
  | succ n ih =>
    rw [←Nat.add_assoc,trace,trace,ih]
    unfold clockStep
    have e (j : Int) : stock (820+(404+n)) j=stock (820+n) j := by
      unfold stock
      exact bit.same (by omega)
    simp only [e]

private theorem period (p s : Bool) (n : Nat) :
    trace (device p s) (1616+n)=trace (device p s) n := by
  rw [show 1616+n=404+(404+(404+(404+n))) by omega,jump,jump,jump,jump]
  simp

def Store (x : Row) (o : Int) (p s : Bool) : Prop :=
  x (o-5)=s ∧ x (o-4)=(!p) ∧ x (o-3)=p ∧ x (o-2)=false

variable {x : Row} {o : Int} {b : Nat} {p s : Bool}

private theorem track (h : Incoming x o b) (u : Store x o p s)
    (t : Nat) (ht : t≤1870 ∨ (0<b ∧ t≤2020)) :
    (frame (shift x o) t (-5),frame (shift x o) t (-4),
      frame (shift x o) t (-3),frame (shift x o) t (-2)) =
    trace (device p s) t := by
  induction t with
  | zero =>
    obtain ⟨r,v,z,w⟩ := u
    rw [Ruler.origin,shift,shift,shift,shift,show (-5:Int)+o=o-5 by omega,
      show (-4:Int)+o=o-4 by omega,show (-3:Int)+o=o-3 by omega,
      show (-2:Int)+o=o-2 by omega,r,v,z,w,trace]
    rfl
  | succ t ih =>
    specialize ih (by omega)
    obtain ⟨r,v⟩ := h.driver t (by omega)
    rw [add,tick,tick,tick,tick,show (-5:Int)+1= -4 by decide,
      show (-5:Int)+2= -3 by decide,show (-4:Int)+1= -3 by decide,
      show (-4:Int)+2= -2 by decide,show (-3:Int)+1= -2 by decide,
      show (-3:Int)+2= -1 by decide,show (-2:Int)+1= -1 by decide,
      show (-2:Int)+2=0 by decide,r,v,trace,←ih]
    rfl

theorem Store.next (u : Store x o p s) (h : Incoming x o b) (pos : 0<b) :
    Store (run x 2020) (o+2020) p (!s) := by
  have q := track h u 2020 (by omega)
  rw [period _ _ 404,(small _ _).1,move,shift,shift,shift,shift,frame,frame,frame,frame,
    show (-5:Int)+o+↑(2020:Nat)=o+2020-5 by omega,
    show (-4:Int)+o+↑(2020:Nat)=o+2020-4 by omega,
    show (-3:Int)+o+↑(2020:Nat)=o+2020-3 by omega,
    show (-2:Int)+o+↑(2020:Nat)=o+2020-2 by omega] at q
  simp only [device,Prod.mk.injEq] at q
  exact q

private theorem before (u : Store x o p s) (h : Incoming x o b) :
    run x 1870 (o+1865)=s ∧ run x 1870 (o+1866)=p ∧
    run x 1870 (o+1867)=p ∧ run x 1870 (o+1868)=true := by
  have q := track h u 1870 (by omega)
  rw [period _ _ 254,(small _ _).2,move,shift,shift,shift,shift,frame,frame,frame,frame,
    show (-5:Int)+o+↑(1870:Nat)=o+1865 by omega,
    show (-4:Int)+o+↑(1870:Nat)=o+1866 by omega,
    show (-3:Int)+o+↑(1870:Nat)=o+1867 by omega,
    show (-2:Int)+o+↑(1870:Nat)=o+1868 by omega] at q
  simp only [Prod.mk.injEq] at q
  exact q


private theorem localPair (y : Row) (j : Int)
    (a : y (j-2)=s) (b : y (j-1)=p) (c : y j=p)
    (d : y (j+1)=true) (e : y (j+2)=true) (f : y (j+3)=false) :
    run y 2 j=(!s) ∧ run y 2 (j+1)=false := by
  have w : Rule30.step y (j-1)=(s ^^ p) ∧ Rule30.step y j=(!p) ∧
      Rule30.step y (j+1)=(!p) ∧ Rule30.step y (j+2)=false := by
    simp only [Rule30.step,localRule,show j-1-1=j-2 by omega,Int.sub_add_cancel,
      Int.add_sub_cancel,show j+1+1=j+2 by omega,show j+2-1=j+1 by omega,
      show j+2+1=j+3 by omega,a,b,c,d,e,f]
    simp
  obtain ⟨r,v,z,t⟩ := w
  change localRule (Rule30.step y (j-1)) (Rule30.step y j) (Rule30.step y (j+1))=_ ∧
    localRule (Rule30.step y (j+1-1)) (Rule30.step y (j+1)) (Rule30.step y (j+1+1))=_
  rw [Int.add_sub_cancel,show j+1+1=j+2 by omega,r,v,z,t]
  cases p <;> cases s <;> decide

/-- The Toffoli output is the right neighbor of a fresh XOR. -/
theorem Store.read (u : Store x o p s) (h : Incoming x o b) :
    run x 1872 (o+1867)=(!s) ∧ run x 1872 (o+1868)=false ∧
    run x 1872 (o+1869)=(p ^^ decide (b≠0)) ∧
    run x 1873 (o+1868)=(s ^^ p ^^ decide (b=0)) := by
  obtain ⟨a,d,c,e⟩ := before u h
  obtain ⟨f,g,_⟩ := h.write
  have pair : run x 1872 (o+1867)=(!s) ∧ run x 1872 (o+1868)=false := by
    rw [show (1872:Nat)=1870+2 by decide,run_add,show o+1868=o+1867+1 by omega]
    refine localPair (run x 1870) (o+1867) (p:=p) (s:=s) ?_ ?_ c ?_ ?_ ?_
    · rw [show o+1867-2=o+1865 by omega]
      exact a
    · rw [show o+1867-1=o+1866 by omega]
      exact d
    · rw [show o+1867+1=o+1868 by omega]
      exact e
    · rw [show o+1867+2=o+1869 by omega]
      exact f
    · rw [show o+1867+3=o+1870 by omega]
      exact g
  have r := h.toffoli.1
  rw [u.2.2.1,u.2.2.2,Bool.not_false,Bool.true_and] at r
  refine ⟨pair.1,pair.2,r,?_⟩
  rw [run,Rule30.step,show o+1868-1=o+1867 by omega,
    show o+1868+1=o+1869 by omega,pair.1,pair.2,r]
  by_cases z : b=0 <;> simp only [z,decide_eq_true_eq,ne_eq,not_true_eq_false,
    decide_false,decide_true] <;> cases p <;> cases s <;> simp [localRule,z]

theorem Store.accumulate (u : Store x o p s) (h : Incoming x o b)
    (i : Nat) (le : i≤b) :
    Store (run x (2020*i)) (o+2020*i) p (s ^^ decide (i%2=1)) := by
  induction i with
  | zero => simpa [run] using u
  | succ i ih =>
    have e := (ih (by omega)).next (h.step i (by omega)) (by omega)
    have v : (!(s ^^ decide (i%2=1)))=(s ^^ decide ((i+1)%2=1)) := by
      by_cases k : i%2=1
      · simp [k,show (i+1)%2≠1 by omega]
      simp [k,show (i+1)%2=1 by omega]
    rw [←run_add,v,show 2020*i+2020=2020*(i+1) by omega,
      show o+2020*i+2020=o+2020*↑(i+1:Nat) by omega] at e
    exact e


end Rule30.Rotor.Front.Pair.Compass.DoubleTape
