import Rule30.ForwardLoomBraidEchoAlarm

/-! Arbitrary further raw frames. A populated, unmarked frame after
reentry writes 0001 and places it behind the unread part of the train. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Seam Watched.Control

def dateAt (u : Word) := 120+20*u.length

variable {a b s q : Bool} {u : Word} {n : Nat}
variable (h : Rejoin.Trail (selected a b s) u q n)
include h

theorem near : ∃x,Holds x (!q) ∧ ∀v,
    run (seed a b s (u++v)) (dateAt u)=machine v x := by
  have g := finalState a b s false false false
  simp only [answer,old,Bool.xor_false,Bool.or_false] at g
  obtain ⟨x,e,r⟩ := h.resume g
  exact ⟨x,e,fun v => by rw [dateAt,run_add,(arrived _ _ _ _).eq];exact (r v).eq⟩

theorem visit (v : Word) :
    let X := run (seed a b s (u++v)) (dateAt u+4)
    X 0=arg v ∧ X 1=false ∧ X 2=q ∧
      Seam.optional X=issued (Seam.after (Rejoin.source (selected a b s) (u++v))
        (4*(63+u.length))) ∧ run X 1 1=(arg v ^^ q) := by
  obtain ⟨x,e,r⟩ := near h
  obtain ⟨y,g,t⟩ := lock v x q e
  rw [behind] at t
  dsimp only
  rw [run_add,r,t.eq,Rejoin.source,Rejoin.raw,←List.append_assoc,
    show 4*(63+u.length)=4*(Rejoin.lead (selected a b s)++u).length by
      rw [List.length_append,Rejoin.length],raw_issue]
  exact meets g (stay v) (arg v)

theorem writes (e : q=true) (v : Word) :
    let ref := Rejoin.source (selected a b s) (u++true::v)
    let t := Rejoin.tagTime (selected a b s) u (true::v) n
    let X := run (seed a b s (u++true::v)) (dateAt u+20)
    Seam.returned X=Seam.loop ∧ Seam.returned X=issued (Seam.after ref (t+1)) ∧
      Seam.after ref (t+4)=entry true v (n+1) := by
  subst q
  obtain ⟨x,g,r⟩ := near h
  obtain ⟨y,d,k⟩ := lock (true::v) x true g
  obtain ⟨z,_,_,c,m⟩ := enabled (script v) d (sensor v)
  have o := (h.generated v).2.2.2
  dsimp only
  rw [o,combine,(h.arrive _).1,run_add,r,show (20:Nat)=4+16 from rfl,
    run_add,k.eq,restBits,c.eq,m]
  exact ⟨rfl,rfl,(occupied v n).same⟩

omit h

theorem series (a b s : Bool) (d n : Nat) :
    let x := seed a b s (Rejoin.series d n)
    (selected a b s=true → firstGap x (140+40*d)) ∧
    (selected a b s=false → ¬doubleLow x ∧ ∀j,beat x j=true) := by
  have g := Rejoin.named (selected a b s) d n
  constructor
  · intro e
    rw [if_pos e] at g
    rw [show 140+40*d=120+date (2*d) by unfold date shift;omega]
    exact (loud _ _ _ _ g).1
  intro e
  rw [if_neg (by simp [e])] at g
  exact quiet _ _ _ _ g

theorem controls (a b u v p : Bool) (d n : Nat) :
    let w := Rejoin.series d n
    let X := repeatRow a b false u v p w
    let held := old a b u v || p
    X 45=old a b u v ∧ X 27=p ∧
    (held=true → firstGap X (116+40*d)) ∧
    (held=false → ¬doubleLow X) := by
  have h := twoPins a b false u v p (Rejoin.series d n)
  simp only [Bool.false_xor] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro e
    have g := resumed a b false u v p (Rejoin.series d n)
    rw [Rejoin.named,if_pos (by simpa [answer] using e),Dated] at g
    rw [show 116+40*d=96+date (2*d) by unfold date shift;omega]
    exact (stage3 _ _ _ _ _ _ _).loud g.2.2
  intro e
  have g := resumed a b false u v p (Rejoin.series d n)
  rw [Rejoin.named,if_neg (by simp [answer,e]),Dated] at g
  exact (stage3 _ _ _ _ _ _ _).quiet g.2.2

end Rule30.ForwardLoom.Braid.Echo
