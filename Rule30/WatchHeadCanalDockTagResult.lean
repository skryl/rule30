import Rule30.WatchHeadCanalDockTagRead

/-! Exact correspondence between the stationary sample and the
actual command, through the first alarm inclusive. The negative
case has no time bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
open Compass.Pulse (Word)

variable {s : Deck} {w : Word} {n t p : Nat} {b : Bool}

theorem correspondence (g : Complete s w.length) (q : Waiting (s.board n w) t) :
    sample (run (s.board n w) t)=some (p,b) ↔
      ∃ j, j<w.length ∧ t=time n w.length+offset j ∧ p=address j ∧ w[j]?=some b ∧
        Grid.ready w j ∧ Inspection s n w j := by
  constructor
  · intro h
    have a : read (run (s.board n w) t)≠0 := by
      intro a
      rw [sample,if_pos a] at h
      contradiction
    obtain ⟨j,l,e⟩ := located g q a
    have v := arrived g q e
    rw [e,visit g l v,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨j,l,e,h.1.symm,(List.getElem?_eq_getElem l).trans (congrArg some h.2),v,
      inspect n g.2.1 v l⟩
  rintro ⟨j,l,rfl,rfl,e,v,_⟩
  rw [List.getElem?_eq_getElem l,Option.some.injEq] at e
  rw [visit g l v,e]

theorem decision (g : Complete s w.length) (q : Waiting (s.board n w) t) :
    detector.fires (run (s.board n w) t) ↔ ∃ p, sample (run (s.board n w) t)=some (p,true) := by
  constructor
  · intro h
    have e : true∈w := by
      apply Classical.byContradiction
      intro a
      exact (g.2.1.works n w (Nat.le_refl _)).2.2.2.2 a t h
    obtain ⟨j,r⟩ := (Grid.occurs w).mp e
    have l := r.hit.2
    have v := Grid.readyAt r
    have a := before g.2.1 q r
    have k : time n w.length+offset j≤t := Nat.le_of_not_gt
      (fun e => (s.tuned n w g.2.1 v l).before t e h)
    exact ⟨address j,(correspondence g q).mpr ⟨j,l,by omega,rfl,r.hit.1,v,inspect n g.2.1 v l⟩⟩
  rintro ⟨p,h⟩
  obtain ⟨j,l,rfl,_,e,v,_⟩ := (correspondence g q).mp h
  exact ((s.tuned n w g.2.1 v l).detect (g.2.1 j l)).mpr
    (Option.some.inj ((List.getElem?_eq_getElem l).symm.trans e))

theorem negative (g : Complete s w.length) (h : true∉w) (n t : Nat) :
    ¬detector.fires (run (s.board n w) t) ∧
    ∀ p b, sample (run (s.board n w) t)=some (p,b) ↔
      ∃ j, j<w.length ∧ t=time n w.length+offset j ∧ p=address j ∧ w[j]?=some b ∧
        Grid.ready w j ∧ Inspection s n w j := by
  have v := (g.2.1.works n w (Nat.le_refl _)).2.2.2.2 h
  exact ⟨v t,fun _ _ => correspondence g (fun i _ => v i)⟩

theorem latest (n : Nat) (b : Bool) :
    let w := [false,false,b]
    let x := Three.deck.board n w
    let t := time n 3
    sample (run x t)=some (4,false) ∧
    sample (run x (t+432))=some (10,false) ∧
    sample (run x (t+28080))=some (16,b) ∧
    (∀ u<t+28080, ¬detector.fires (run x u)) ∧
    (detector.fires (run x (t+28080)) ↔ b=true) := by
  intro w x t
  have h : Grid.ready w 2 := by
    intro i g
    by_cases e : i<2
    · have p := g.hit.1
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [w] at p
    omega
  have a : Complete Three.deck w.length := triple
  have v := Three.deck.tuned n w Three.covered h (by simp [w])
  exact ⟨visit (n:=n) a (j:=0) (by simp [w]) (fun i _ => Nat.zero_le i),
    visit (n:=n) a (j:=1) (by simp [w]) (fun i e => Nat.le_trans (by decide : 1≤2) (h _ e)),
    visit (n:=n) a (j:=2) (by simp [w]) h,v.before,v.detect (a.2.1 2 (by simp [w]))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Tag
