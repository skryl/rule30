import Rule30.WatchHeadCanalDockEchoSource

/-! Each reached trial exposes the actual active tap, including
when the head was produced by the first command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

def Trial (s : Deck) (m : Nat) (w : Word) (j : Nat) (v : Word) :=
  let x := sender s m w
  let u := onsetAt w.length j
  let t := x.P*u
  let k := 2*j+1
  let b := v.head?.getD true
  let y := iterateSource CTS.next (source w) k
  let r := x.tap (address j)
  (code s m).row w=x.x ∧ x.Loaded prog ∧ Age.Run prog x 0 k u ∧
  y=last (v++[true,false]) ∧ y.phase=goal.mark ∧ y.tape.head?=some b ∧
  count (source w) k=1 ∧ (∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i)) ∧
  x.State y u ∧
  (∃ d, x.RawMove (Fast.shape prog) (x.row u) d ∧ 0<d ∧ x.State (CTS.next y) (u+d)) ∧
  r+↑t=0 ∧ x.row u r=(!b) ∧
  (∀ i<t, ¬detector.fires (run x.x i)) ∧
  (x.Mark 2 1 (x.row u) ↔ b=true) ∧
  (detector.fires (run x.x t) ↔ x.Mark 2 1 (x.row u)) ∧
  (∀ z, detector.fires (trial (run x.x t) (r+↑t) z) ↔ z=false)

variable {s : Deck} {m j : Nat} {w v : Word}

theorem trialAt (p : Slot s (offset j) (address j))
    (h : w.length≤m) (u : 2*j+1<m) (e : w=prior j++v) :
    Trial s m w j v := by
  let x := sender s m w
  have f : x.Loaded prog := loaded _ _ _
  have g : x.E=launch 0 w := rfl
  have a : x.P*onsetAt w.length j=tick w.length+offset j := align _ _
  obtain ⟨r,b,c,k,d⟩ := history e
  obtain ⟨y,l,z⟩ := active f g e
  have q := available p h u e
  obtain ⟨i,t⟩ := q.live p x rfl rfl _ a
  refine ⟨placed s m w,f,live f g e,r,b,c,k,d,y,z,i,t,?_,l,?_,?_⟩
  · intro b g
    exact q.before b (Nat.lt_of_lt_of_eq g a)
  · change detector.fires (run (board s m w) (x.P*onsetAt w.length j)) ↔ _
    rw [a]
    exact (q.detect p).trans l.symm
  intro z
  change detector.fires (trial (run x.x (x.P*onsetAt w.length j))
    (x.tap (address j)+↑(x.P*onsetAt w.length j)) z) ↔ _
  rw [i,a]
  exact q.edit p z

theorem labelled (g : Tag.Good s) (p : Slot s (offset j) (address j))
    (l : j<3) (h : w.length≤m) (u : 2*j+1<m) (e : w=prior j++v) :
    let t := tick w.length+offset j
    Tag.sample (run (board s m w) t)=some (address j,v.head?.getD true) ∧
    ∀ i≤t, Tag.read (run (board s m w) i)=
      if tick w.length≤i then Tag.due (i-tick w.length) else 0 := by
  intro t
  have q := available p h u e
  have a (i : Nat) (r : i≤t) : Tag.read (run (board s m w) i)=
      if tick w.length≤i then Tag.due (i-tick w.length) else 0 := by
    have z := (q.after i).2
    rw [Tag.same (y:=run (s.base (tick w.length)) i) (fun i l => z _ (by unfold t at r;omega)),
      Tag.reference g]
    have o : i≤tick w.length+s.gap := by have := p.bound;unfold t at r;omega
    simp only [o,and_true]
  refine ⟨?_,a⟩
  have f : Tag.due (offset j)=address j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> decide
  have b : address j≠0 := by unfold address;omega
  rw [Tag.sample,a t (Nat.le_refl _)]
  unfold t
  rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,f,if_neg b,q.literal p,Bool.not_not]

theorem accepted (p : Slot s (offset j) (address j))
    (h : w.length≤m) (u : 2*j+1<m) (e : w=prior j++v)
    (r : v.head?.getD true=true) :
    marked w ∧ detector.eventually ((code s m).row w) ∧
      (∀ i<tick w.length+offset j, ¬detector.fires (run (board s m w) i)) ∧
      detector.fires (run (board s m w) (tick w.length+offset j)) := by
  have q := available p h u e
  have f := (q.detect p).mpr r
  obtain ⟨_,a,b,_⟩ := history e
  rw [placed]
  exact ⟨⟨_,a,b.trans (congrArg some r)⟩,⟨_,f⟩,q.before,f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
