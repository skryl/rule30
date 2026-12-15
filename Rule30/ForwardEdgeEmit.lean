import Rule30.ForwardEdgeWrite

/-!
Compose the write protocol for a production of arbitrary length.
No output means the same parked pair survives the entire command.
A nonempty production moves it by three ranks per emitted letter.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data panel)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level date point)
open ForwardLocal (Fast)

inductive Emit (d : Nat) : Word → Desk → Edge → Desk → Edge → Prop
  | done {x z} : Emit d [] x z x z
  | put {x z t y q e b w} : Write d z b x t y →
      Emit d w (coast d x t) y q e → Emit d (b::w) x z q e

variable {p : Program} {O n d : Nat} {z y e : Edge} {w v : Word}
  {x a b : Desk} {Ready : Desk → Prop}

theorem Emit.unique (h : Emit d v x z a y) (g : Emit d v x z b e) : a=b ∧ y=e := by
  induction h generalizing b e with
  | done => cases g;exact ⟨rfl,rfl⟩
  | put h _ ih =>
    cases g with
    | put g k =>
      obtain ⟨rfl,rfl⟩ := h.unique g
      exact ih k

theorem Track.emit (s : Track p O z n w) (f : Fast O (data p).length Ready)
    (g : Ready x) (h : O+x.time=date n w) (v : Word) :
    ∃ a y, Emit (data p).length v x z a y ∧ Track p O y n (w++v) ∧
      Ready a ∧ O+a.time=date n (w++v) := by
  induction v generalizing x z w with
  | nil => rw [List.append_nil];exact ⟨_,_,.done,s,g,h⟩
  | cons b v ih =>
    obtain ⟨t,y,i,j,_,k⟩ := s.write f g h b
    have r := ForwardBounce.point_depth true n w
    have q := ForwardBounce.point_depth true n (w++[b])
    change O+x.time=point true n w at h
    change O+t=point true n (w++[b]) at k
    rw [←h] at r
    rw [←k] at q
    have l := f.move g r (Nat.le_of_lt i.forward) q (ForwardBounce.deeper ..)
    obtain ⟨a,e,u,o,m,c⟩ := ih j l k
    rw [List.append_assoc] at o c
    exact ⟨_,_,.put i u,o,m,c⟩

theorem Track.growth (s : Track p O z n w) (f : Fast O (data p).length Ready)
    (g : Ready x) (h : O+x.time=date n w) (i : Emit (data p).length v x z a y) :
    ray y.port=(panel p).tap (level n w+1+3*v.length) ∧
      (v=[] → y=z) ∧ (v≠[] → ray y.port<ray z.port) := by
  obtain ⟨_,_,k,l,_⟩ := s.emit f g h v
  obtain ⟨rfl,rfl⟩ := k.unique i
  have r : level n (w++v)+1=level n w+1+3*v.length := by
    simp [level,Queue.limit];omega
  refine ⟨by rw [l.position,r],?_,?_⟩
  · rintro rfl
    cases i
    rfl
  intro m
  rw [l.position,s.position,r]
  apply (panel p).decreasing
  have u : 0<v.length := by cases v <;> simp_all
  omega

end Rule30.ForwardEdge
