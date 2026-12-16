import Rule30.DoubleRelayBobbinTrackLatch
import Rule30.DoubleRelayBobbinTrackTriple

/-! Once a singleton is reached, three read bits ten commands apart
repeat every forty literal commands. If all sweeps have at least
two cells this pattern is impossible. The queue never empties. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false
set_option maxRecDepth 2048

def seed (P : Word) := Weave.start (machine P).compile (false,[false])

theorem thick (P : Word) (s : State) (h : s.2≠[]) (j : Nat) :
    0<((machine P).state s j).2.length := by
  have a := wide P s j
  have := List.length_pos_iff.mpr h
  apply Nat.pos_of_ne_zero
  intro u
  rw [u,Nat.mul_zero] at a
  omega

theorem forever (P : Word) (s : State) (h : s.2≠[]) (j : Nat) :
    (iterateSource CTS.next (Weave.start (machine P).compile s) j).tape≠[] := by
  intro z
  have t : Weave.Stops (machine P).compile s := ⟨j,z⟩
  obtain ⟨k,e⟩ := ((machine P).terminal s).mp t
  exact List.length_pos_iff.mp (thick P s h k) e

theorem half (P : Word) (p : Bool) :
    iterateSource CTS.next (Weave.start (machine P).compile (p,[false])) 20 =
      Weave.start (machine P).compile (!p,[false]) := by
  have r : Weave.cost (machine P).compile (p,[false])=20 := by cases p <;> rfl
  rw [←r,Weave.step,Machine.exactly]
  cases p <;> rfl

theorem forty (P : Word) : iterateSource CTS.next (seed P) 40=seed P := by
  rw [seed,show (40:Nat)=20+20 from rfl,Code.plus,half,half]
  rfl

theorem cycle (P : Word) (i : Nat) :
    iterateSource CTS.next (seed P) (40*i)=seed P := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,Code.plus,ih,forty]

theorem sample (P : Word) {x : CTS.Config (Weave.program (machine P).compile)} {j : Nat}
    (h : iterateSource CTS.next x j=seed P) : Triple x j := by
  have d := Weave.middleAt (machine P).compile (false,[false])
  rw [show 8*(false,[false]).2.length=8 from rfl] at d
  unfold Triple High
  rw [Code.plus,Code.plus,h,seed,half,show (10:Nat)=8+2 from rfl,Code.plus,d]
  exact ⟨rfl,rfl,rfl⟩

theorem to_seed (P : Word) (s : State) (h : s.2.length=1) :
    ∃k,(machine P).state s k=(false,[false]) := by
  rcases s with ⟨p,w⟩
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp h
  cases p
  · exact ⟨2,rfl⟩
  exact ⟨1,rfl⟩

theorem periodic (P : Word) (s : State)
    (h : ∃k,((machine P).state s k).2.length=1) :
    ∃j,∀i,iterateSource CTS.next (Weave.start (machine P).compile s) (j+40*i)=seed P ∧
      Triple (Weave.start (machine P).compile s) (j+40*i) := by
  obtain ⟨k,g⟩ := h
  obtain ⟨u,e⟩ := to_seed P _ g
  have r := (machine P).reached s (k+u)
  rw [Machine.advance,e] at r
  refine ⟨Weave.clock (machine P).compile s (k+u),fun i => ?_⟩
  have v : iterateSource CTS.next (Weave.start (machine P).compile s)
      (Weave.clock (machine P).compile s (k+u)+40*i)=seed P := by
    rw [Code.plus,r]
    exact cycle P i
  exact ⟨v,sample P v⟩

private theorem route (P : Word) (p b : Bool) :
    12≤(Weave.middle ((machine P).route p b)).length := by
  cases p <;> cases b
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  change 12≤(Weave.middle (P.map some ++ [none] ++ [some false] ++ [])).length
  rw [List.append_nil]
  unfold Weave.middle
  rw [List.flatMap_append,List.flatMap_append,List.length_append,List.length_append]
  change 12≤(_+4)+8
  omega

theorem middle (P : Word) (s : State) :
    12*s.2.length≤(Weave.middle (Weave.stream (machine P).compile s)).length := by
  rcases s with ⟨p,w⟩
  change 12*w.length≤(Weave.middle (w.flatMap ((machine P).route p))).length
  induction w with
  | nil => exact Nat.zero_le _
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.flatMap_cons,
      Weave.middle,List.flatMap_append,List.length_append]
    exact Nat.add_le_add (route P p b) ih

private theorem first_wide (P : Word) (s : State) (h : 2≤s.2.length) :
    16≤(Weave.start (machine P).compile s).tape.length := by
  change 16≤(Weave.input s.2).length
  rw [Weave.length]
  omega

theorem quiet (P : Word) (s : State)
    (h : ∀k,2≤((machine P).state s k).2.length) (j : Nat) :
    ¬Triple (Weave.start (machine P).compile s) j := by
  intro r
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := (machine P).compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have a : (Weave.start c s).tape.length=8*s.2.length := Weave.length _
    have z : 2≤s.2.length := h 0
    have b : 16≤y.tape.length :=
      Nat.le_trans (by omega : 16≤12*s.2.length) (middle P s)
    by_cases t : j<8*s.2.length
    · have f : iterateSource CTS.next (Weave.start c s) (Weave.start c s).tape.length=y :=
        by rw [a];exact Weave.middleAt c s
      exact Triple.split (Triple.first s.2) (Triple.second (Weave.stream c s)) f b (a.symm ▸ t) r
    have u (k : Nat) : 2≤((machine P).state ((machine P).turn s) k).2.length := by
      have v := h (1+k)
      rw [Machine.advance] at v
      exact v
    have v := Triple.later (Weave.middleAt c s) (Nat.le_of_not_gt t) r
    have e : iterateSource CTS.next y y.tape.length =
        Weave.start c ((machine P).turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((machine P).exactly s)
    by_cases f : j-8*s.2.length<y.tape.length
    · exact Triple.split (Triple.second (Weave.stream c s)) (Triple.first _) e
        (first_wide _ _ (u 0)) f v
    exact ih _ (show j-8*s.2.length-y.tape.length<j by omega) _ u (Triple.later e (by omega) v)

theorem occurs (P : Word) (s : State) (h : s.2≠[]) :
    (∃j,Triple (Weave.start (machine P).compile s) j) ↔
      ∃k,((machine P).state s k).2.length=1 := by
  constructor
  · rintro ⟨j,r⟩
    apply Classical.byContradiction
    intro g
    apply quiet P s _ j r
    intro k
    have d := thick P s h k
    have e : ((machine P).state s k).2.length≠1 := fun z => g ⟨k,z⟩
    omega
  intro v
  obtain ⟨j,z⟩ := periodic P s v
  exact ⟨_,(z 0).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
