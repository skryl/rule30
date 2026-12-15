import Rule30.DoubleTapeTrace

/-! Two ordinary data cells next to the command. Before arrival both
return exactly every 2020 ticks. Two local updates at the reader turn
the right counter's positive bit into the control of a Toffoli gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

private def pairStep (t : Nat) (v : Bool × Bool) :=
  let u := !stock (820+t) (-1)
  (v.1 ^^ (v.2 || u),v.2 ^^ (u || stock (820+t) 0))

private def signal (p q : Bool) : Nat → Bool × Bool
  | 0 => (p,q)
  | t+1 => pairStep t (signal p q t)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem small (p q : Bool) :
    signal p q 202=(p,q) ∧ signal p q 52=(p,!q) := by
  cases p <;> cases q <;> decide +kernel

private theorem cycle (p q : Bool) (n t : Nat) :
    signal p q (202*n+t)=signal p q t := by
  have one (i : Nat) : signal p q (202+i)=signal p q i := by
    induction i with
    | zero => exact (small p q).1
    | succ i ih =>
      rw [←Nat.add_assoc,signal,signal,ih]
      unfold pairStep
      have e (j : Int) : stock (820+(202+i)) j=stock (820+i) j := by
        unfold stock
        exact bit.same (by omega)
      simp only [e]
  induction n with
  | zero => simp
  | succ n ih => rw [show 202*(n+1)+t=202+(202*n+t) by omega,one,ih]

variable {x : Row} {o : Int} {b : Nat}

private theorem track (h : Incoming x o b)
    (t : Nat) (ht : t≤1870 ∨ (0<b ∧ t≤2020)) :
    (frame (shift x o) t (-3),frame (shift x o) t (-2)) =
      signal (x (o-3)) (x (o-2)) t := by
  induction t with
  | zero =>
    rw [Ruler.origin,shift,shift,show (-3:Int)+o=o-3 by omega,
      show (-2:Int)+o=o-2 by omega,signal]
  | succ t ih =>
    specialize ih (by omega)
    obtain ⟨u,v⟩ := h.driver t (by omega)
    rw [add,tick,tick,show (-3:Int)+1= -2 by decide,show (-3:Int)+2= -1 by decide,
      show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,u,v,signal,←ih]
    rfl

private theorem before (h : Incoming x o b) :
    run x 1870 (o+1867)=x (o-3) ∧ run x 1870 (o+1868)=(!x (o-2)) := by
  have e := track h 1870 (by omega)
  rw [move,shift,shift,frame,frame,show (-3:Int)+o+↑(1870:Nat)=o+1867 by omega,
    show (-2:Int)+o+↑(1870:Nat)=o+1868 by omega,
    cycle _ _ 9 52,(small _ _).2] at e
  exact Prod.mk.inj e

theorem Incoming.carry (h : Incoming x o b) (i : Nat) (le : i≤b) :
    run x (2020*i) (o+2020*i-3)=x (o-3) ∧
    run x (2020*i) (o+2020*i-2)=x (o-2) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have e := track (h.step i (by omega)) 2020 (by omega)
    rw [move,shift,shift,frame,frame,←run_add,cycle _ _ 10 0,signal,p,q,
      show 2020*i+2020=2020*(i+1) by omega,
      show (-3:Int)+(o+2020*i)+↑(2020:Nat)=o+2020*↑(i+1:Nat)-3 by omega,
      show (-2:Int)+(o+2020*i)+↑(2020:Nat)=o+2020*↑(i+1:Nat)-2 by omega] at e
    exact Prod.mk.inj e


private theorem high (h : Incoming x o b) : run x 1870 (o+1872)=true := by
  obtain ⟨z,edge,head⟩ := h
  have l := (head.right 187).1
  have e := (Ruler.front edge 1870).2 2 (by decide)
  rw [move,shift,frame,show (2:Int)+o+↑(1870:Nat)=o+1872 by omega] at e
  rw [e]
  by_cases low : b=0
  · subst b
    exact (l.2.1.1 4 (by decide)).trans (by decide)
  rw [l.early 2 (by omega)]
  decide

private theorem gate2 (u : Row) (j : Int) (p q z : Bool)
    (a : u (j-2)=p) (b : u (j-1)=q) (c : u j=true)
    (d : u (j+1)=false) (e : u (j+2)=z) (f : u (j+3)=true) :
    run u 2 j=(p ^^ (q && z)) ∧ run u 2 (j+1)=q := by
  have w : Rule30.step u (j-1)=(!p) ∧ Rule30.step u j=(!q) ∧
      Rule30.step u (j+1)=(!z) ∧ Rule30.step u (j+2)=true := by
    simp only [Rule30.step,localRule,show j-1-1=j-2 by omega,Int.sub_add_cancel,
      Int.add_sub_cancel,show j+1+1=j+2 by omega,show j+2-1=j+1 by omega,
      show j+2+1=j+3 by omega,a,b,c,d,e,f]
    simp
  obtain ⟨r,s,t,v⟩ := w
  change localRule (Rule30.step u (j-1)) (Rule30.step u j) (Rule30.step u (j+1))=_ ∧
    localRule (Rule30.step u (j+1-1)) (Rule30.step u (j+1)) (Rule30.step u (j+1+1))=_
  rw [Int.add_sub_cancel,show j+1+1=j+2 by omega,r,s,t,v]
  cases p <;> cases q <;> cases z <;> decide

/-- Store P at o-3 and the complement of R at o-2. The live positive
bit controls P XOR (R AND positive). The independent operand R is
available unchanged next to that result. -/
theorem Incoming.toffoli (h : Incoming x o b) :
    run x 1872 (o+1869)=(x (o-3) ^^ ((!x (o-2)) && decide (b≠0))) ∧
    run x 1872 (o+1870)=(!x (o-2)) := by
  obtain ⟨p,q⟩ := before h
  obtain ⟨r,s,t,_⟩ := h.write
  rw [show (1872:Nat)=1870+2 by decide,run_add]
  rw [show o+1870=o+1869+1 by omega]
  refine gate2 (run x 1870) (o+1869) (x (o-3)) (!x (o-2)) (decide (b≠0)) ?_ ?_ r ?_ ?_ ?_
  · rw [show o+1869-2=o+1867 by omega]
    exact p
  · rw [show o+1869-1=o+1868 by omega]
    exact q
  · rw [show o+1869+1=o+1870 by omega]
    exact s
  · rw [show o+1869+2=o+1871 by omega]
    exact t
  rw [show o+1869+3=o+1872 by omega]
  exact high h


end Rule30.Rotor.Front.Pair.Compass.DoubleTape
