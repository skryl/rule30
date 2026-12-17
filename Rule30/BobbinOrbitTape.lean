import Rule30.BobbinOrbitFlush

/-!
The growing branch. Each third turn adds one new Y before the
active block. Every older record is consumed and replaced before
that active block reaches the head.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def letter (k : Nat) := if k%3=0 then X else if k%3=1 then P else Z
def size (r k : Nat) := r+k/3
def mark (r : Nat) : Nat → Nat
  | 0 => 4
  | k+1 => mark r k+stride (size r k)
def switch (b : Bool) := if b then H else X

variable (r k : Nat) {t : Nat} {x w : Word}

theorem length (k : Nat) : (letter k).length=5 := by
  unfold letter
  split <;> first | rfl | split <;> rfl

theorem rotate :
    Sends 4 4 (bank (size r k) (letter k)) (bank (size r (k+1)) (letter (k+1))) := by
  unfold size letter
  by_cases h : k%3=0
  · rw [if_pos h,if_neg (by omega),if_pos (by omega),show (k+1)/3=k/3 by omega]
    exact (steady _).join ⟨rfl,rfl⟩
  by_cases q : k%3=1
  · rw [if_neg h,if_pos q,if_neg (by omega),if_neg (by omega),show (k+1)/3=k/3 by omega]
    exact (steady _).join ⟨rfl,rfl⟩
  rw [if_neg h,if_neg q,if_pos (by omega),show r+(k+1)/3=r+k/3+1 by omega,
    bank,bank,copies.back,List.append_assoc]
  exact (steady _).join ⟨rfl,rfl⟩

theorem live : At (seed r false) (mark r k) 4 (bank (size r k) (letter k)) := by
  induction k with
  | zero => exact start r false
  | succ k ih =>
    have h := ih.pass (rotate r k)
    rw [count _ (length k)] at h
    exact h

theorem late : k+4≤mark r k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [mark,stride];omega

theorem infinite (t : Nat) : line source (seed r false) t≠[] := by
  intro h
  have a := late r t
  have q := Bobbin.blank _ _ (mark r t-t) h
  rw [Nat.add_sub_of_le (by omega),(live r t).2] at q
  have l := congrArg List.length q
  rw [count _ (length t),List.length_nil,stride] at l
  omega

theorem decision (b : Bool) (t : Nat) :
    line source (seed r b) t=[] ↔ b=true ∧ 4+cost r≤t := by
  cases b
  · simp [infinite]
  simpa using exhausts r (start r true) t

theorem turn (g : At x t 4 (bank r w)) : At x (t+5*r) 4 (w++copies Y r) := by
  have a := Fifo.sweep (x:=copies Y r) (y:=w) g.2
  rw [g.1,(steady _).2,copies.length,show Y.length=5 by rfl] at a
  have h : t%5=4 := congrArg Fin.val g.1
  refine ⟨?_,a⟩
  apply Fin.ext
  change (t+5*r)%5=4
  omega

theorem branch (b : Bool) (g : At x t 4 (bank r (switch b))) :
    At x (t+5*r+4) 3 (b::bank r P) ∧
    line source x (t+stride r)=bank r P++(if b then [false] else []) := by
  have a := turn r g
  have y : switch b=[false,true,false,false]++[b] := by cases b <;> rfl
  have c := a.2
  rw [y,List.append_assoc] at c
  have d := Fifo.sweep (x:=[false,true,false,false]) c
  rw [a.1] at d
  have l : phase (t+5*r+4)=3 := by
    have f : t%5=4 := congrArg Fin.val g.1
    apply Fin.ext
    change (t+5*r+4)%5=3
    omega
  have h : line source x (t+5*r+4)=b::bank r P := d
  refine ⟨⟨l,h⟩,?_⟩
  have z := Fifo.sweep (x:=[b]) (y:=bank r P) h
  rw [l,show t+5*r+4+[b].length=t+stride r by rw [List.length_singleton,stride];omega] at z
  cases b <;> exact z

theorem checkpoint : At (seed r false) (mark r (3*k)) 4 (bank (r+k) X) := by
  have h := live r (3*k)
  simpa [size,letter] using h

theorem contact :
    At (seed r false) (mark r (3*k)+5*(r+k)+4) 3 (false::bank (r+k) P) :=
  (branch (r+k) false (checkpoint r k)).1

end Rule30.ForwardLoom.Bobbin.Orbit
