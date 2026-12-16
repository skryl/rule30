import Rule30.DoubleRelayBobbinTrackLatchBellTurn
import Rule30.DoubleRelayBobbinTrackLatchBellOrigin

/-! Three elapsed residues on four consecutive highs suffice.
The shorter signature uses the extra certificate on a ten-command
gap immediately followed by fourteen. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
set_option Elab.async false

def four (d : Nat → Nat) (i : Nat) := d i=3 ∧ d (i+1)=3 ∧ d (i+2)=4

set_option synthInstance.maxSize 4096 in
private theorem check : ∀p : Fin 8,∀n : Fin 9,let d := n.val+6
    valid p.val d → tone p.val d=3 →
      p.val≠0 ∧ (p.val=4 → d=14) ∧ ((p.val+d)%8=0 ∨ (2≤(p.val+d)%8 ∧ (p.val+d)%8≤5)) := by
  simp only [valid]
  decide +kernel

variable {P v : Word} {H : Prop} {r : Nat → Nat} {i j k l : Nat}

theorem three (g : valid (i%8) (j-i)) (a : tone (i%8) (j-i)=3) :
    i%8≠0 ∧ (i%8=4 → j-i=14) ∧ (j%8=0 ∨ (2≤j%8 ∧ j%8≤5)) := by
  have l := g.1
  have e := g.2.1
  have h := check ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at h
  rw [show j-i-6+6=j-i by omega,show (i%8+(j-i))%8=j%8 by omega] at h
  exact h g a

theorem short_decode (a : valid (i%8) (j-i)) (b : valid (j%8) (k-j))
    (c : valid (k%8) (l-k)) (u : tone (i%8) (j-i)=3)
    (w : tone (j%8) (k-j)=3) (z : tone (k%8) (l-k)=4) :
    (j=i+10 ∧ k=j+14) ∨ (k=j+10 ∧ l=j+20) := by
  obtain ⟨p,q⟩ := ((three a u).2.2.resolve_left (three b w).1)
  have e := (refine_edge c).1 z
  rcases ((refine_edge b).2 w).2.2 p q e.2.1 with g|g
  · have d := ((refine_edge a).2 u).2.1 g
    have f := (three b w).2.1 g
    omega
  · have d := ((refine_edge b).2 w).2.1 g
    have f := e.2.2 (.inr g)
    omega

theorem quartet (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    {launch : Bool} (g : four (digit (dates P v launch r)) i) : H := by
  have a := e i
  have b := e (i+1)
  have c := e (i+2)
  unfold four digit dates at g
  rw [value t h launch a,value t h launch b,value t h launch c] at g
  rcases short_decode (legal h a) (legal h b) (legal h c) g.1 g.2.1 g.2.2 with ⟨u,y⟩|⟨u,y⟩
  · exact ten_fourteen h a b u y
  · exact h.explicit.mp ⟨r (i+1),b.1,u ▸ c.1,y ▸ c.2.1⟩

theorem four_late (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (launch : Bool) (n : Nat) : (∃i,n≤i ∧ four (digit (dates P v launch r)) i) ↔ H := by
  constructor
  · rintro ⟨i,_,p⟩
    exact quartet t h e p
  intro x
  obtain ⟨j,a,b⟩ := (detection t h e launch n).mpr x
  exact ⟨j+1,by omega,b.2⟩

theorem literal_four {x : Row} (y : Meter.Ready x (Meter.slot 0))
    {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) (k : Nat) :
    (∃i,k≤i ∧ four (station p s x) i) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [truth p s y]
  exact four_late tuned (Script.correct p s) (reading (Script.correct p s)).1 false k

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
