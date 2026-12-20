import Rule30.TrackSpoolSpindleThreadBoard

/-!
All operands have exactly the same influence on the western stock
through the end of a cycle. The stock can therefore be analyzed
against a single reference orbit, even for an infinite continuation.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Rule30.Forward (Op)
open StripPlan (Part)
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000

def Quiet (x : Row) (j : Int) (n : Nat) :=
  Before x (cut j (n+1)) 0 (60+312*(n+2))

variable {x y : Row} {j : Int} {w : Nat → Op} {b : Bool} {n t : Nat} {ps : List Part}

theorem Border.equal (a : Border x j t) (b : Border y j t) :
    x j=y j ∧ (x j || x (j+1))=(y j || y (j+1)) := by
  obtain ⟨p,h,u⟩ := a
  obtain ⟨q,g,v⟩ := b
  have t := h 0 (by decide)
  have s := h 1 (by decide)
  have z := g 0 (by decide)
  have r := g 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at t s z r
  rw [t,s,z,r]
  exact (by decide : ∀p q : Fin 4,eff p.val=eff q.val →
    p.val.testBit 0=q.val.testBit 0 ∧
      (p.val.testBit 0 || p.val.testBit 1)=(q.val.testBit 0 || q.val.testBit 1)) p q
    (u.trans v.symm)

theorem Before.equal (a : Before x j 0 t) (b : Before y j 0 t) (z : ∀r,r<j → x r=y r) :
    ∀r,r<j → frame x t r=frame y t r := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact z
  | succ t ih =>
    have g := ih (fun i l => a i (by omega)) (fun i l => b i (by omega))
    have e := (a t (by omega)).equal (b t (by omega))
    intro r l
    rw [HiddenTile.advance,HiddenTile.advance,localRule,localRule,g _ l]
    by_cases m : r+1=j
    · rw [show r+2=j+1 by omega,m,e.2]
    rw [g (r+1) (by omega)]
    by_cases q : r+2=j
    · rw [q,e.1]
    rw [g (r+2) (by omega)]

theorem Quiet.equal (a : Quiet x j n) (b : Quiet y j n)
    (z : ∀r,r<cut j (n+1) → x r=y r) :
    ∀r,r<endAt j n → frame x (time n) r=frame y (time n) r := by
  intro r l
  rw [time,Ruler.add,Ruler.add y]
  unfold endAt at l
  apply light_cone
  intro i _ p
  exact Before.equal a b z i (by omega)

theorem Mounted.quiet (h : Mounted x j b w n ps) : Quiet x j n := by
  obtain ⟨g,_⟩ := h.go h.openGate.original (fun _ _ => rfl)
  have q := g.shield h.openGate.original.2 (by rw [commands,data,if_neg (by omega)]) (Nat.le_refl _)
  rw [show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega] at q
  exact h.early.join (by decide) q

theorem Mounted.unchanged (h : Mounted x j b w n ps) (d : Bool) :
    ∀r,r<endAt j n → frame (edit x j d) (time n-41) r=frame x (time n) r := by
  have f : ∀r,r<j → frame (edit x j d) 19 r=frame x 60 r := by
    intro r l
    rw [show frame x 60=frame (frame x 41) 19 from Ruler.add x 41 19]
    apply light_cone
    intro i _ a
    rw [edit,Forward.put,if_neg (by omega)]
  have a := h.openGate.switched d
  have z : commands w n (n+1)=hold := by rw [commands,data,if_neg (by omega)]
  have q := (h.go a f).1.shield a.2 z (Nat.le_refl _)
  have g := h.openGate.original
  have t := (h.go g (fun _ _ => rfl)).1.shield g.2 z (Nat.le_refl _)
  rw [show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega] at q t
  intro r l
  rw [show time n-41=19+312*(n+2)+8 by unfold time;omega,time,Ruler.add,Ruler.add x,
    Ruler.add,Ruler.add x]
  unfold endAt cut at l
  apply light_cone
  intro i _ u
  exact Before.equal q t (fun m e => f _ (by unfold cut at e;omega)) i (by unfold cut;omega)

end Rule30.TrackSpool.Spindle.Thread
