import Rule30.QueueVetoConvoyPolarity

/-! A change of selected tick by any whole number of third-tap
toggle periods leaves the initial row through that tap unchanged.
This includes the tap itself even when the control bit reverses. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
namespace Slot
variable (w v : Slot)

theorem rootKept (i : Int) (h : w.r≤i) : w.seed i=w.root i := by
  have d := w.distances
  rw [w.upper _ (by omega),blank,Copper.upper _ _ _ _ _ h]

theorem sharedHead (c : w.c=v.c) (j : w.i=v.i) :
    ∀i≥w.r,w.seed i=v.seed i := by
  have r : w.r=v.r := by rw [r,r,c,j]
  intro i e
  rw [w.rootKept _ e,v.rootKept _ (by omega),root,root,nominal,nominal,
    rate,rate,c,j,r]

theorem rotated (k : Nat) (i : Int) (h : w.l<i) :
    frame w.seed (w.t+w.c.P*2^(w.i+3)*k) i=w.lane i := by
  induction k with
  | zero => simpa using w.kept i h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have f := Ruler.front (w.clock.change (w.i+3)) (w.t+w.c.P*2^(w.i+3)*k)
    rw [Clock.row,←Ruler.add,Nat.add_comm (w.clock.P*2^(w.i+3)),w.taps.2.2] at f
    exact (f.2 i h).trans ih

private theorem unroll {x y : Row} {u r : Int} {t : Nat}
    (h : ∀i≥r,x i=y i) (a : ∀i>u,frame x t i=frame y t i) :
    ∀i>u,x i=y i := by
  have b (n : Nat) : ∀i≥r-↑n,i>u → x i=y i := by
    induction n with
    | zero => intro i l _;exact h i (by omega)
    | succ n ih =>
      intro i l v
      by_cases e : x i=y i
      · exact e
      have f : Rightmost x y i := ⟨e,fun j z => ih j (by omega) (by omega)⟩
      exact False.elim ((Ruler.front f t).1 (a i v))
  exact fun i v => b (r-i).toNat i (by omega) v

theorem common (c : w.c=v.c) (j : w.i=v.i) (k : Nat)
    (t : v.t=w.t+w.c.P*2^(w.i+3)*k) :
    w.l=v.l ∧ w.a=v.a ∧ ∀i≥w.l,w.seed i=v.seed i := by
  have d := w.distances
  have y := v.distances
  have r : w.r=v.r := by rw [r,r,c,j]
  have h := w.sharedHead v c j
  have p : w.lane=v.lane := by
    funext i
    by_cases f : w.r≤i
    · rw [←w.rotated k _ (by omega),←t,Ruler.same h _ _ f,v.kept _ (by omega)]
    rw [w.clear _ (by omega),v.clear _ (by omega)]
  have q : w.T=v.T := by rw [T,T,c,j]
  have e : w.l=v.l := by
    unfold l toe g g2 middle g1
    rw [r,q,p]
  have a : w.a=v.a := by rw [Slot.a,Slot.a,p,r]
  have m : ∀i>w.l,w.seed i=v.seed i := by
    refine unroll (t:=v.t) h ?_
    intro i l
    rw [v.kept _ (by omega),t,w.rotated _ _ l,p]
  refine ⟨e,a,fun i s => ?_⟩
  rcases (show w.l=i ∨ w.l<i by omega) with f|f
  · subst i
    by_cases z : w.seed w.l=v.seed w.l
    · exact z
    have z' := (Ruler.front (show Rightmost w.seed v.seed w.l from ⟨z,m⟩)
      (w.nominal [w.a,false,false])).1
    rw [w.thirdLow,nominal,rate,c,j,a,e,←Slot.rate,←Slot.nominal,v.thirdLow] at z'
    contradiction
  exact m i f

theorem complement (c : w.c=v.c) (j : w.i=v.i)
    (t : v.t=w.t+w.c.P*2^(w.i+3)) :
    w.l=v.l ∧ w.a=v.a ∧ (∀i≥w.l,w.seed i=v.seed i) ∧ v.b=(!w.b) := by
  obtain ⟨e,a,m⟩ := w.common v c j 1 (by simpa)
  refine ⟨e,a,m,?_⟩
  have f := Ruler.front (w.clock.change (w.i+3)) w.t
  rw [Clock.row,←Ruler.add,Nat.add_comm,w.taps.2.2] at f
  have b : frame w.seed v.t w.l≠frame w.seed w.t w.l := by rw [t];exact f.1
  have g : frame v.seed v.t v.l=v.b := v.path.next
  rw [Ruler.same m _ _ (Int.le_refl _),e,g,←e] at b
  exact (Bool.eq_not_of_ne b).trans (congrArg Bool.not w.path.next)

end Slot
end Rule30.QueueVeto.Convoy
