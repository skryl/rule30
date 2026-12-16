import Rule30.DoubleRelayBobbinTrackLatchReader

/-! Four positive-only tests. Each recognizes three successive highs
of the latch orbit. The 10,14 case uses the first eight positions of
the X generation, in addition to the mod-four spacing invariant. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Four
open HiddenTile.Ivy.Fifo (Word)
open Weave (State Machine)
set_option Elab.async false

def Pattern (d e : Nat) : Prop :=
  d=10 ∧ (e=10 ∨ e=14) ∨ d=14 ∧ e=6 ∨ d=6 ∧ e=10

def Hit (r : Nat → Prop) (j : Nat) :=
  ∃ d e, Pattern d e ∧ r j ∧ r (j+d) ∧ r (j+d+e)

theorem mono {r s : Nat → Prop} {j : Nat} (h : Hit r j)
    (g : ∀i,r i → s i) : Hit s j := by
  obtain ⟨d,e,a,u,v,w⟩ := h
  exact ⟨d,e,a,g _ u,g _ v,g _ w⟩

variable {q : CTS.Program}

private theorem cross {x : CTS.Config q} {i t d : Nat} (a : Triple.Aligned t x.tape)
    (h : High x i) (k : High x (i+d)) (l : i<x.tape.length)
    (u : d=6 ∨ d=10 ∨ d=14) : i+4<x.tape.length ∧ x.tape.length≤i+d := by
  have e := a.2 i ((Timing.cut x i l).2.symm.trans h)
  refine ⟨e.1,?_⟩
  apply Nat.le_of_not_gt
  intro p
  have g := a.2 _ ((Timing.cut x (i+d) p).2.symm.trans k)
  omega

private def Room (w : Word) :=
  16≤w.length ∧ (20≤w.length ∨ ∀i,i<6 → w[i]?=some true → i≤1)

private theorem roomX (w : Word) (h : 2≤w.length) : Room (Weave.input w) := by
  refine ⟨by rw [Weave.length];omega,Or.inr ?_⟩
  intro i l e
  cases w with
  | nil => contradiction
  | cons a w =>
    have p : i<(Weave.letter a).length := by cases a <;> change i<8 <;> omega
    rw [Weave.input,List.flatMap_cons,List.getElem?_append_left p] at e
    have s : ∀b,∀j : Fin 6,(Weave.letter b)[j.val]?=some true → j.val≤1 := by decide
    exact s a ⟨i,l⟩ e

private theorem split {x y : CTS.Config q} {n m i : Nat}
    (a : Triple.Aligned n x.tape) (b : Triple.Aligned m y.tape)
    (f : iterateSource CTS.next x x.tape.length=y) (s : Room y.tape)
    (l : i<x.tape.length) (r : Hit (High x) i) : False := by
  obtain ⟨d,e,z,p,u,v⟩ := r
  unfold Pattern at z
  obtain ⟨c,g⟩ := cross a p u l (by omega)
  let j := i+d-x.tape.length
  have h : x.tape.length+j=i+d := by unfold j;omega
  have k : j+5≤d := by omega
  have t : j<y.tape.length := by have := s.1;omega
  have j1 : High y j := by
    rw [High,←h,Code.plus,f] at u;exact u
  have j2 : High y (j+e) := by
    rw [High,←h,Nat.add_assoc,Code.plus,f] at v;exact v
  have w := (cross b j1 j2 t (by omega)).2
  have y16 := s.1
  rcases s.2 with y20|y6
  · omega
  have d1 := y6 j (by omega) ((Timing.cut y j t).2.symm.trans j1)
  omega

private theorem later {x y : CTS.Config q} {i k : Nat} (e : iterateSource CTS.next x k=y)
    (d : k≤i) (r : Hit (High x) i) : Hit (High y) (i-k) := by
  subst y
  obtain ⟨a,b,v,p,u,w⟩ := r
  refine ⟨a,b,v,?_⟩
  unfold High
  rw [←Code.plus,←Code.plus,←Code.plus,show k+(i-k)=i by omega,
    show k+(i-k+a)=i+a by omega,show k+(i-k+a+b)=i+a+b by omega]
  exact ⟨p,u,w⟩

theorem quiet (P : Word) (s : State)
    (h : ∀k,2≤((machine P).state s k).2.length) (j : Nat) :
    ¬Hit (High (Weave.start (machine P).compile s)) j := by
  intro r
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := (machine P).compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have a : (Weave.start c s).tape.length=8*s.2.length := Weave.length _
    have z : 2≤s.2.length := h 0
    have b : Room y.tape := by
      have g : 12*s.2.length≤y.tape.length := middle P s
      exact ⟨by omega,Or.inl (by omega)⟩
    by_cases t : j<8*s.2.length
    · have f : iterateSource CTS.next (Weave.start c s) (Weave.start c s).tape.length=y :=
        by rw [a];exact Weave.middleAt c s
      exact split (Triple.first s.2) (Triple.second (Weave.stream c s)) f b (a.symm ▸ t) r
    have u (k : Nat) : 2≤((machine P).state ((machine P).turn s) k).2.length := by
      have v := h (1+k)
      rw [Machine.advance] at v
      exact v
    have v := later (Weave.middleAt c s) (Nat.le_of_not_gt t) r
    have e : iterateSource CTS.next y y.tape.length =
        Weave.start c ((machine P).turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((machine P).exactly s)
    by_cases f : j-8*s.2.length<y.tape.length
    · exact split (Triple.second (Weave.stream c s)) (Triple.first _) e
        (roomX _ (u 0)) f v
    exact ih _ (show j-8*s.2.length-y.tape.length<j by omega) _ u (later e (by omega) v)

theorem unit {P w : Word} (h : w≠[]) {j : Nat} (r : Hit (High (initial P w)) j) :
    ∃k,((machine P).state (false,w) k).2.length=1 := by
  apply Classical.byContradiction
  intro e
  apply quiet P (false,w) _ j r
  intro k
  have a := thick P (false,w) h k
  have b : ((machine P).state (false,w) k).2.length≠1 := fun z => e ⟨k,z⟩
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Four
