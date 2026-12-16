import Rule30.DoubleRelayBobbinTrackThree
import Rule30.DoubleRelayBobbinTrackActivity

/-! Count the pending high commands, at every raw time. The count
cannot decrease through an X generation or increase through a Y
generation. Each live sweep boundary has at least two highs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Shape
open HiddenTile.Ivy.Fifo (Word)
open Weave (State Machine)
set_option Elab.async false

variable {P : Word}

theorem high_letters (u : Word) : highs (Weave.input u)=u.length := by
  induction u with
  | nil => rfl
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input,highs_add,ih,
      show highs (Weave.letter b)=1 by cases b <;> rfl,List.length_cons,Nat.add_comm]

private theorem written (h : P≠[]) (i : Fin 8) (e : i.val%4≤1) :
    1≤highs ((table P).rules i) := by
  have z : i=0 ∨ i=1 ∨ i=4 ∨ i=5 := by omega
  rcases z with rfl|rfl|rfl|rfl
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  have a : (table P).rules (5 : Fin 8) = long P := by
    have u := fixed P
    change [_,_,_,_,_,(table P).rules (5:Fin 8),_,_] = _ at u
    exact congrArg (fun x : List Word => x[5]?.getD []) u
  rw [a]
  have d := (long_records h).bounds.2
  rw [long_length] at d
  omega

private theorem add_high {x : CTS.Config (table P)} (h : P≠[])
    (e : x.tape.head?=some true → x.phase.val%4≤1) :
    highs x.tape≤highs (CTS.next x).tape := by
  rw [CTS.next]
  cases t : x.tape with
  | nil => rw [t];exact Nat.le_refl _
  | cons b w =>
    rw [show highs (b::w)=highs [b]+highs w from highs_add [b] w]
    cases b
    · change 0+highs w≤highs w;omega
    have z := written h x.phase (e (by rw [t];rfl))
    change 1+highs w≤highs (w++_)
    rw [highs_add,Nat.add_comm 1]
    exact Nat.add_le_add_left z _

private theorem residue {x : CTS.Config (table P)} {i k : Nat}
    (a : Triple.Aligned k x.tape) (b : x.phase.val%4=0)
    (l : i<x.tape.length) (g : High x i) :
    let m := (iterateSource CTS.next x i).phase.val%4
    m=k ∨ m=k+1 := by
  obtain ⟨h,d⟩ := Timing.cut x i l
  have f := (a.2 i (d.symm.trans g)).2
  rw [h]
  change (x.phase.val+i)%8%4=k ∨ (x.phase.val+i)%8%4=k+1
  omega

theorem rises (h : P≠[]) (s : State) {i : Nat} (d : i≤8*s.2.length) :
    s.2.length≤highs (iterateSource CTS.next (Weave.start (machine P).compile s) i).tape := by
  induction i with
  | zero => change s.2.length≤highs (Weave.input s.2);rw [high_letters];exact Nat.le_refl _
  | succ i ih =>
    rw [iter_next]
    apply Nat.le_trans (ih (by omega))
    apply add_high h
    intro g
    have e : (Weave.slot s.1).val%4=0 := by cases s.1 <;> rfl
    have a := residue (P:=P) (x:=Weave.start (machine P).compile s) (i:=i)
      (Triple.first s.2) e (by change _<(Weave.input s.2).length;rw [Weave.length];omega) g
    dsimp only at a
    omega

theorem falls (P : Word) (p : Bool) (t : Weave.Script) {i j : Nat} (l : i≤j)
    (d : j≤(Weave.middle t).length) :
    highs (iterateSource CTS.next (Weave.pivot (machine P).compile p t) j).tape ≤
      highs (iterateSource CTS.next (Weave.pivot (machine P).compile p t) i).tape := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero l];exact Nat.le_refl _
  | succ j ih =>
    by_cases r : i=j+1
    · rw [r];exact Nat.le_refl _
    rw [iter_next]
    refine Nat.le_trans (no_increase ?_) (ih (by omega) (by omega))
    intro g
    have e : (Weave.slot p).val%4=0 := by cases p <;> rfl
    have a := residue (P:=P) (x:=Weave.pivot (machine P).compile p t) (i:=j)
      (Triple.second t) e (by change _<(Weave.middle t).length;omega) g.2
    dsimp only at a
    rw [g.1] at a
    contradiction

theorem live_count (hP : P≠[]) (s : State) (h : ¬Weave.Stops (machine P).compile s)
    (i : Nat) :
    2≤highs (iterateSource CTS.next (Weave.start (machine P).compile s) i).tape := by
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    let c := (machine P).compile
    let t := Weave.stream c s
    have l := Triple.large h
    by_cases r : i≤8*s.2.length
    · exact Nat.le_trans l (rises hP s r)
    have g := Triple.future h
    by_cases u : i≤Weave.cost c s
    · rw [show i=8*s.2.length+(i-8*s.2.length) by omega,Code.plus,Weave.middleAt]
      have d : i-8*s.2.length≤(Weave.middle t).length := by
        change i≤8*s.2.length+(Weave.middle t).length at u
        omega
      apply Nat.le_trans _ (falls P s.1 t d (Nat.le_refl _))
      let y := Weave.pivot c s.1 t
      have e : iterateSource CTS.next y y.tape.length =
          Weave.start c ((machine P).turn s) := by
        rw [Code.cycle]
        change Code.pass (Weave.pivot _ _ _) = _
        rw [Weave.second]
        exact congrArg (Weave.start c) ((machine P).exactly s)
      change 2≤highs (iterateSource CTS.next y y.tape.length).tape
      rw [e]
      change 2≤highs (Weave.input _)
      rw [high_letters]
      exact Triple.large g
    have p : 0<Weave.cost c s := by unfold Weave.cost;omega
    rw [show i=Weave.cost c s+(i-Weave.cost c s) by omega,Code.plus,Weave.step]
    rw [show Weave.turn c s=(machine P).turn s from (machine P).exactly s]
    exact ih _ (by omega) _ g

end Rule30.DoubleRelay.Bobbin.Track.Shape
