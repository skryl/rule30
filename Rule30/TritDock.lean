import Rule30.TritArrival
namespace Rule30.TritLatch
open Packet Latched

def back (t : Nat) : Nat → Nat → Bool
  | 0, n => tape linker n
  | d+1, n => (pairs (back (t+1) d) (phasePair t) (n+1)).1

def Controller (x : Row) (d t : Nat) :=
  ∀ n : Nat, x (-(d:Int)-n)=back t d n

def Same (x y : Row) (d : Nat) := ∀ i : Int, 1-(d:Int)≤i → x i=y i

variable {x y : Row} {d t m : Nat} {b : Bool} {s : Fin 3} {w : Nat → Fin 3}

private theorem same_next (h : Same x y (d+1)) : Same (step x) (step y) d := by
  intro i hi
  rw [step,step,h _ (by omega),h _ (by omega),h _ (by omega)]

private theorem rewind (a : Nat → Bool) (u : Bool×Bool)
    (e : Edge x (1-↑(d+1:Nat)) t) (q : u=phasePair t)
    (h : ∀ n : Nat, x (-↑(d+1:Nat)-n)=(pairs a u (n+1)).1) (i : Nat) :
    step x (-(d:Int)-i) = a i := by
  have v : (x (-(d:Int)-i) || x (-(d:Int)-i+1)) =
      ((pairs a u i).1 || (pairs a u i).2) := by
    match i with
    | 0 =>
      rw [pairs,q,show -(d:Int)-↑(0:Nat)=1-↑(d+1:Nat) by omega]
      exact e.2
    | 1 =>
      rw [show -(d:Int)-↑(1:Nat) = -↑(d+1:Nat)-↑(0:Nat) by omega,h,
        show -↑(d+1:Nat)-↑(0:Nat)+1=1-↑(d+1:Nat) by omega,e.1,q]
      rfl
    | i+2 =>
      rw [show -(d:Int)-↑(i+2:Nat)= -↑(d+1:Nat)-↑(i+1:Nat) by omega,h,
        show -↑(d+1:Nat)-↑(i+1:Nat)+1= -↑(d+1:Nat)-↑i by omega,h]
      rfl
  rw [step,show -(d:Int)-i-1= -↑(d+1:Nat)-i by omega,h,localRule,v]
  change ((a i ^^ _) ^^ _)=_
  simp [Bool.xor_assoc]

theorem Controller.next (h : Controller x (d+1) t) (e : Edge x (1-↑(d+1:Nat)) t) :
    Controller (step x) d (t+1) := by
  intro i
  exact rewind _ _ e rfl h i

theorem Controller.terminal (h : Controller x 0 t) : Program x linker := by
  intro n
  simpa only [Int.natCast_zero,Int.neg_zero,Int.zero_sub,back] using h n

theorem Same.run (u : Same x y d) (ht : t≤d) : Same (Rule30.run x t) (Rule30.run y t) (d-t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    have r := ih (by omega)
    rw [show d-t=d-(t+1)+1 by omega] at r
    exact same_next r

theorem follows (h : Controller x d 0) (u : Same x y d) (v : Approaches y d)
    (ht : t≤d) : Controller (run x t) (d-t) t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have r := ih (by omega)
    have eq := u.run (t:=t) (by omega)
    have e := (v t (by omega)).1
    have g : Edge (run x t) (1-↑(d-t:Nat)) t := by
      rw [Edge,eq _ (by omega),eq _ (by omega)]
      exact e
    rw [show d-t=d-(t+1)+1 by omega] at r g
    exact r.next g

theorem terminal (h : Controller x d 0) (u : Same x y d) (v : Approaches y d) :
    Program (run x d) linker := by
  have k := follows h u v (Nat.le_refl _)
  rw [Nat.sub_self] at k
  exact k.terminal

theorem waiting (h : Controller x d 0) (u : Same x y d) (v : Approaches y d)
    (ht : t<d) : ¬pulse.fires (run x t) := by
  have arrived := terminal h u v
  by_cases one : d-t=1
  · exact before (by rw [←show t+1=d by omega] at arrived;exact arrived)
  by_cases three : d-t=3
  · exact before_three (by rw [←run_add,show t+3=d by omega];exact arrived)
  exact (v t ht).2 (by omega) three _ (u.run (Nat.le_of_lt ht))

theorem arrival (u : Same x y (216*m))
    (v : trit.Ready y (origin m) s w) :
    Has (run x (216*m)) 1 16 (trit.state (trit.advance s w m)) := by
  have eq := u.run (Nat.le_refl _)
  intro i hi
  rw [eq _ (by omega)]
  exact destination m v i hi

theorem delivers (h : Controller x (216*m) 0) (u : Same x y (216*m))
    (v : trit.Ready y (origin m) s w) (q : trit.advance s w m=stateBit b) (t : Nat) :
    pulse.fires (run x t) ↔ 216*m+21≤t ∧ (t-(216*m+21))%17=0 ∧ b=true := by
  have a := approaches m v
  by_cases lt : t<216*m
  · simp [waiting h u a lt,show ¬216*m+21≤t by omega]
  have r := arrival u v
  rw [q] at r
  have d := dock (terminal h u a) r (t-216*m)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt),Nat.sub_sub,
    show 21≤t-216*m ↔ 216*m+21≤t by omega] at d
  exact d

end Rule30.TritLatch
