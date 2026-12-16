import Rule30.DoubleRelayBobbinTrackLatchTiles

/-! Consecutive real high commands. A pair can straddle the two
generations of one sweep, or a whole sweep boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
open Weave (State slot)
set_option Elab.async false

variable {q : CTS.Program} {i j : Nat} {x y : CTS.Config q}

def Adj (x : CTS.Config q) (i j : Nat) :=
  High x i ∧ High x j ∧ i<j ∧ ∀k,i<k → k<j → ¬High x k

def valid (p d : Nat) :=
  6≤d ∧ d≤14 ∧ (d=6 → p%4=2) ∧
    (p%4≤1 → (8≤d+p%2 ∧ d+p%2≤11) ∨ (4≤p ∧ d+p%2=14))

theorem Adj.drop (a : Adj x i j) (t : Nat) (b : t≤i)
    (e : iterateSource CTS.next x t=y) : Adj y (i-t) (j-t) := by
  subst y
  obtain ⟨u,v,p,s⟩ := a
  unfold Adj High
  rw [←Code.plus,←Code.plus,Nat.add_sub_of_le b,Nat.add_sub_of_le (by omega : t≤j)]
  refine ⟨u,v,by omega,?_⟩
  intro k l r
  rw [←Code.plus]
  exact s _ (by omega) (by omega)

theorem Adj.cross {a b c d : Nat → Prop} (g : Adj x i j)
    (s : Segment x.tape a b) (r : Segment y.tape c d)
    (e : iterateSource CTS.next x x.tape.length=y) (l : i<x.tape.length) :
    inside i (j-i) ∨ (b (x.tape.length-i) ∧ ∃n,c n ∧ j=x.tape.length+n) := by
  obtain ⟨u,v,p,f⟩ := g
  have w := (Timing.cut x i l).2.symm.trans u
  by_cases h : j<x.tape.length
  · left
    apply s.inner
    refine ⟨w,(Timing.cut x j h).2.symm.trans v,p,?_⟩
    intro k a b t
    exact f k a b ((Timing.cut x k (by omega)).2.trans t)
  obtain ⟨m,z,o⟩ := s.last
  obtain ⟨n,t,q⟩ := r.first
  have k : i=m := by
    apply Nat.le_antisymm (z.2 i w)
    apply Nat.le_of_not_gt
    intro a
    have c := bound z.1
    exact f m a (by omega) ((Timing.cut x m c).2.trans z.1)
  have y : j=x.tape.length+n := by
    have e1 := bound t.1
    by_cases a : x.tape.length+n<j
    · exact False.elim (f _ (by omega) a
        (by rw [High,Code.plus,e];exact (Timing.cut y n e1).2.trans t.1))
    rw [High,show j=x.tape.length+(j-x.tape.length) by omega,Code.plus,e] at v
    have e2 := t.2 _ ((Timing.cut y _ (by omega : j-x.tape.length<y.tape.length)).2.symm.trans v)
    omega
  exact Or.inr ⟨k.symm ▸ o,n,q,y⟩

private theorem from_inside (p : Bool) (i d : Nat) (u : inside i d) :
    valid (((slot p).val+i)%8) d := by
  unfold inside at u
  unfold valid
  cases p <;> simp [slot] <;> omega

theorem first_jump (P : Word) (s : State) (h : s.2≠[])
    (g : Adj (Weave.start (machine P).compile s) i j)
    (l : i<8*s.2.length) :
    valid (iterateSource CTS.next (Weave.start (machine P).compile s) i).phase.val (j-i) := by
  let x := Weave.start (machine P).compile s
  let y := Weave.pivot (machine P).compile s.1 (Weave.stream (machine P).compile s)
  have a : x.tape.length=8*s.2.length := Weave.length s.2
  have e : iterateSource CTS.next x x.tape.length=y := by rw [a];exact Weave.middleAt _ _
  have t : i<x.tape.length := by omega
  rw [(Timing.cut x i t).1]
  change valid (((slot s.1).val+i)%8) (j-i)
  rcases g.cross (wordX h) (wordY P s.1 h) e t with d|⟨u,n,v,b⟩
  · exact from_inside _ _ _ d
  change endX (x.tape.length-i) at u
  change j=x.tape.length+n at b
  unfold endX at u
  unfold beginY at v
  unfold valid
  cases f : s.1 <;> rw [f] at v <;> simp [slot] at v ⊢ <;> omega

theorem second_jump (P : Word) (s : State) (h : s.2≠[])
    (g : Adj (Weave.pivot (machine P).compile s.1 (Weave.stream (machine P).compile s)) i j)
    (l : i<(Weave.middle (Weave.stream (machine P).compile s)).length) :
    valid (iterateSource CTS.next (Weave.pivot (machine P).compile s.1
      (Weave.stream (machine P).compile s)) i).phase.val (j-i) := by
  let t := Weave.stream (machine P).compile s
  let x := Weave.pivot (machine P).compile s.1 t
  let y := Weave.start (machine P).compile ((machine P).turn s)
  have e : iterateSource CTS.next x x.tape.length=y := by
    rw [Code.cycle]
    change Code.pass (Weave.pivot _ _ _)=_
    rw [Weave.second]
    exact congrArg (Weave.start (machine P).compile) ((machine P).exactly s)
  have z : ((machine P).turn s).2≠[] := by
    have := retain P s
    exact List.length_pos_iff.mp (by have := List.length_pos_iff.mpr h;omega)
  rw [(Timing.cut x i l).1]
  change valid (((slot s.1).val+i)%8) (j-i)
  have w : Segment x.tape (beginY s.1) (endY s.1) := wordY P s.1 h
  rcases g.cross w (wordX z) e l with d|⟨u,n,v,b⟩
  · exact from_inside _ _ _ d
  have a := w.aligned
  change endY s.1 (x.tape.length-i) at u
  change j=x.tape.length+n at b
  unfold endY at u
  unfold beginX at v
  unfold valid
  cases f : s.1 <;> rw [f] at u <;> simp [slot] at u ⊢ <;> omega

theorem jumps (P : Word) (s : State) (h : s.2≠[])
    (g : Adj (Weave.start (machine P).compile s) i j) :
    valid (iterateSource CTS.next (Weave.start (machine P).compile s) i).phase.val (j-i) := by
  induction i using Nat.strongRecOn generalizing j s with
  | ind i ih =>
    by_cases l : i<8*s.2.length
    · exact first_jump P s h g l
    let c := (machine P).compile
    let n := Weave.cost c s
    have a : 0<n := by unfold n Weave.cost;have := List.length_pos_iff.mpr h;omega
    have y := g.2.2.1
    by_cases r : i<n
    · have v := g.drop _ (by omega : 8*s.2.length≤i) (Weave.middleAt c s)
      have d : i-8*s.2.length<(Weave.middle (Weave.stream c s)).length := by
        unfold n Weave.cost at r;omega
      have f := second_jump P s h v d
      rw [←Weave.middleAt,←Code.plus,Nat.add_sub_of_le (by omega : 8*s.2.length≤i),
        show j-8*s.2.length-(i-8*s.2.length)=j-i by omega] at f
      exact f
    have z : (Weave.turn c s).2≠[] := by
      rw [show Weave.turn c s=(machine P).turn s from (machine P).exactly s]
      have := retain P s
      exact List.length_pos_iff.mp (by have := List.length_pos_iff.mpr h;omega)
    have v := g.drop _ (by omega : n≤i) (Weave.step c s)
    have f := ih (i-n) (by omega) _ z v
    rw [←Weave.step,←Code.plus,Nat.add_sub_of_le (by exact Nat.le_of_not_gt r),
      show j-n-(i-n)=j-i by omega] at f
    exact f

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
