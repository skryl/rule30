import Rule30.CanalBallotJunctionBoot

/-! The unmodified nonlinear sender computes all four words pq1.
After the decision every continuing trajectory supplies all future
slots by the ordinary pulse law. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Cycle (solo pair)
set_option Elab.async false

variable {x : Row} {b : Int} {p q e u v : Bool} {k n : Nat} {y : Nat → Row}

theorem readings (b : Int) (u v : Bool)
    (h : Repair.Show y (b-41-82*↑n) (33+258*n) u v) :
    read y b (9+3*n)=(if u then solo else pair) ∧
    read y b (10+3*n)=[!(u ^^ v)] ∧
    read y b (11+3*n)=(if u=v then solo else []) := by
  unfold read date tape
  simp only [if_neg (show ¬9+3*n<8 by omega),if_neg (show ¬10+3*n<8 by omega),
    if_neg (show ¬11+3*n<8 by omega),if_neg (show 9+3*n≠8 by omega),
    if_neg (show 10+3*n≠8 by omega),if_neg (show 11+3*n≠8 by omega),
    show (9+3*n-9)/3=n by omega,show (10+3*n-9)/3=n by omega,show (11+3*n-9)/3=n by omega,
    show (9+3*n-9)%3=0 by omega,show (10+3*n-9)%3=1 by omega,show (11+3*n-9)%3=2 by omega]
  exact h

theorem firstRead (y : Nat → Row) (b : Int) :
    read y b 9=Repair.zero (y 33) (b-41) ∧
    read y b 10=Repair.one (y 53) (b-41) ∧
    read y b 11=Repair.two (y 129) (b-41) := by
  rw [show Repair.zero (y 33) (b-41)=Repair.zero (y 33) (b-41-82*↑(0:Nat)) by simp,
    show Repair.one (y 53) (b-41)=Repair.one (y 53) (b-41-82*↑(0:Nat)) by simp,
    show Repair.two (y 129) (b-41)=Repair.two (y 129) (b-41-82*↑(0:Nat)) by simp]
  exact ⟨rfl,rfl,rfl⟩

theorem Seed.suffix (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=true) (l : 12≤k) :
    read (path x (b-41) e u v) b k=(Cycle.current (choice p q ((e ^^ u) ^^ v)) k).tape := by
  let n := (k-12)/3
  obtain ⟨i,j,c⟩ := readings b false false (h.later a r n)
  have z := (finalForm p q e u v).2.2
  rw [r] at z
  have m := Cycle.cycle z (n+1)
  have t := Cycle.cycle z (n+2)
  rcases show k=9+3*(n+1) ∨ k=10+3*(n+1) ∨ k=11+3*(n+1) by unfold n;omega with g|g|g
  · rw [g,i,show 9+3*(n+1)=Cycle.turn (n+1)+1 by unfold Cycle.turn;omega,m.2.1]
    rfl
  · rw [g,j,show 10+3*(n+1)=Cycle.turn (n+1)+2 by unfold Cycle.turn;omega,m.2.2]
    rfl
  rw [g,c,show 11+3*(n+1)=Cycle.turn (n+2) by unfold Cycle.turn;omega,t.1]
  rfl

theorem Seed.display (h : Seed x b p q) (a : allowed e u v=true)
    (k : Nat) (c : Cycle.Covers (choice p q ((e ^^ u) ^^ v)) k) :
    read (path x (b-41) e u v) b k=(Cycle.current (select p q e u v k) k).tape := by
  by_cases l : k<8
  · rw [select,if_pos l];exact h.boot _ _ _ l
  obtain ⟨f,g,j,w⟩ := h.front a
  have o := firstRead (path x (b-41) e u v) b
  have r := finalForm p q e u v
  by_cases z : k=8
  · subst k
    change Junction.eight (path x (b-41) e u v 14) (b-41)=(Cycle.current (choice p q e) 8).tape
    exact f.trans (form p q e).1.symm
  by_cases m : k=9
  · subst k
    rw [o.1]
    change _=
      (Cycle.current (choice p q (e ^^ u)) 9).tape
    rw [g,(form p q (e ^^ u)).2.1,Bool.xor_assoc]
  rw [select,if_neg l,if_neg z,if_neg m]
  by_cases y : k=10
  · subst k
    rw [o.2.1]
    exact j.trans r.1.symm
  by_cases d : k=11
  · subst k
    rw [o.2.2]
    exact w.trans r.2.1.symm
  have p := c.resolve_left (by omega)
  rw [r.2.2,Bool.not_eq_false'] at p
  exact h.suffix a p (by omega)

theorem Seed.outcome (h : Seed x b p q) (a : allowed e u v=true) (i : Nat) :
    let y := path x (b-41) e u v
    let d := choice p q ((e ^^ u) ^^ v)
    (Cycle.halt d ↔ ∀t,¬hit (y t) (b-41-41*↑i)) ∧
    (¬Cycle.halt d → FirstAt (fun t => hit (y t) (b-41-41*↑i)) (129+129*i)) := by
  dsimp only
  rw [Cycle.outcome,(finalForm p q e u v).2.2]
  cases r : result p q e u v with
  | false => exact ⟨iff_of_true rfl (h.deny a r i),fun g => False.elim (g rfl)⟩
  | true =>
    have g := (h.deliver a r i).1
    exact ⟨iff_of_false (by decide) (fun z => z _ g.1),fun _ => g⟩

theorem simulation (h : Seed x b p q) :
    (∀k,Cycle.Covers (p,q) k → read (run x) b k=(Cycle.current (p,q) k).tape) ∧
    (∀i : Nat, (Cycle.halt (p,q) ↔ ∀t,¬hit (run x t) (b-41-41*↑i)) ∧
      (¬Cycle.halt (p,q) → First x (b-41-41*↑i) (129+129*i))) := by
  have a : allowed false false false=true := rfl
  constructor
  · intro k c
    have z := h.display a k c
    rw [genuine,show select p q false false false k=(p,q) by simp [select,choice]] at z
    exact z
  intro i
  have r := h.outcome a i
  rw [genuine] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
