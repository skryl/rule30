import Rule30.TwoFiveRearm

/-! A one-site change at an arbitrarily late return reverses every
subsequent signed test and borrow in the zero-operand loop. -/
namespace Rule30.Two.Feedback.Five.Rearm
open Rotor.Front (shift move)
open Routing.Op (LeftEq)
open Recurrent (toggle)

def Ready (x : Row) (d : Command) :=
  LeftEq x (Guarded.tape (fun _ => d.tile) 0) ∧ x 1=true

variable {x : Row} {d : Command} {n k : Nat}

theorem Ready.advance (a : Ready x d) :
    Step (align x d) d ∧ Ready (next x d) d ∧ next x d 0=d.apply (x 0) := by
  let p : Guarded.Stream := fun _ => d.tile
  have b := Guarded.supply p 0
  rw [Guarded.repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at b
  obtain ⟨s,l,r,g⟩ := tile.send (d:=d) (y:=Guarded.tape p 0) (a.1.trans b) a.2
  exact ⟨s,⟨l,g⟩,r⟩

theorem Ready.edited (a : Ready x d) : Ready (toggle x 0) d := by
  refine ⟨?_,(if_neg (by decide : (1:Int)≠0)).trans a.2⟩
  intro i hi
  rw [toggle,if_neg (by omega),a.1 _ hi]

theorem checkpoint.next (x : Row) (d : Command) (i : Nat) :
    checkpoint x d (i+1)=Rearm.next (checkpoint x d i) d := by
  rw [shift_next,checkpoint,checkpoint,move,←Ruler.add]
  funext j
  rw [elapsedAt,elapsedAt,Nat.mul_succ,shift,shift,shift,rayAt,rayAt,Nat.mul_succ]
  congr 1
  omega

theorem Ready.atStep (a : Ready x d) (i : Nat) : Ready (checkpoint x d i) d := by
  induction i with
  | zero =>
    rw [show checkpoint x d 0=x by funext i;simp [checkpoint,elapsedAt,rayAt,shift,Ruler.origin]]
    exact a
  | succ i ih => rw [checkpoint.next];exact ih.advance.2.1

theorem initial (n k : Nat) (b : Bool) : Ready (start n k b) (loop n k) :=
  ⟨fun _ hi => if_pos hi,by simp [start,Guarded.constant,Guarded.seed]⟩

theorem response (a : Ready x (loop n k)) (j : Nat) :
    checkpoint (toggle x 0) (loop n k) j 0=(!checkpoint x (loop n k) j 0) := by
  induction j with
  | zero => simp [checkpoint,elapsedAt,rayAt,shift,Ruler.origin,toggle]
  | succ j ih =>
    rw [checkpoint.next,checkpoint.next,(a.edited.atStep j).advance.2.2,
      (a.atStep j).advance.2.2,ih]
    simp [Command.apply,loop]

theorem trigger (a : Ready x (loop n k)) :
    Ruler.frame (inlet (align x (loop n k)) n) 5911 200=(!x 0) := by
  have e := (a.advance.1.signed n (Nat.le_refl _)).2.1
  change Ruler.frame (inlet (align x (loop n k)) n) 5911 200=
    hit (align x (loop n k)) n n at e
  rw [e,hit,decide_eq_true rfl,Bool.and_true,align,shift,
    show pin n+ -pin (loop n k).count=0 by change pin n+ -pin n=0;omega]

def test (d : Command) (x : Row) := Ruler.frame (inlet (align x d) d.count) 5911 200

theorem switch (n k : Nat) (b : Bool) (i j : Nat) :
    let d := loop n k
    let y := checkpoint (start n k b) d i
    let z := toggle y 0
    let u := checkpoint y d j
    let v := checkpoint z d j
    (∀ s, z s≠y s ↔ s=0) ∧ Step (align u d) d ∧ Step (align v d) d ∧
    test d v=(!test d u) ∧ port (align v d) d=(!port (align u d) d) := by
  let d := loop n k
  let y := checkpoint (start n k b) d i
  have a : Ready y d := (initial n k b).atStep i
  have u := a.atStep j
  have v := a.edited.atStep j
  refine ⟨fun s => Recurrent.toggle_one ..,u.advance.1,v.advance.1,?_,?_⟩
  · unfold test
    rw [show (loop n k).count=n by rfl,trigger v,trigger u,response a]
  rw [v.advance.1.borrow,u.advance.1.borrow,align,align,shift,shift,
    show pin d.count+ -pin d.count=0 by omega,response a]
  simp [d,Command.apply,loop]

end Rule30.Two.Feedback.Five.Rearm
