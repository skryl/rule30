import Rule30.TrackChimeFrostFlightPointResult

/-! Sufficiency of the sampled pairs through the output.
On any other raw row agreeing at these sites and times the
observer can reproduce the same trajectory and report. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive Probe (P : CTS.Program) (x : Row) (init : Memo) : Nat → Nat → Prop
  | first {i n b} : Visit P x init i n none → look x 0 i n=some b → slot P i b≠[] →
      Probe P x init (i+1) (direct i n b)
  | next {i n b} : Probe P x init i n → look x 0 i n=some b →
      Probe P x init (i+1) (direct i n b)

def Query (P : CTS.Program) (x : Row) (init : Memo) (i n k : Nat) :=
  (∃q,Visit P x init i n q ∧ k=attempt q) ∨ (Probe P x init i n ∧ k=0)

def Matches (P : CTS.Program) (init : Memo) (x y : Row) (T : Nat) :=
  ∀i n k,Query P x init i n k → instant i n k≤T → pairAt x i n k=pairAt y i n k

variable {P : CTS.Program} {w : Word} {x y : Row} {init q : Memo} {T i n j t : Nat}

theorem noProbes (h : init≠none) : ¬Probe P x init i n := by
  intro s
  induction s with
  | first v => exact stays v h rfl
  | next _ _ ih => exact ih

theorem replaySurvey (m : Matches P init x y T) (h : Survey x i n j t)
    (v : Probe P x init i n) (l : instant j t 0≤T) : Survey y i n j t := by
  induction h with
  | @terminal i n g =>
    apply Survey.terminal
    rw [look,←m i n 0 (.inr ⟨v,rfl⟩) l];exact g
  | @next i n j t b a s ih =>
    have e := Nat.le_trans (order (Survey.next a s)).2 l
    refine .next (b:=b) ?_ (ih (.next v a) l)
    rw [look,←m i n 0 (.inr ⟨v,rfl⟩) e];exact a

theorem replayVisit (e : start w init) (m : Matches P init (seed w) y T)
    (v : Visit P (seed w) init i n q) (l : instant i n (attempt q)≤T) :
    Visit P y init i n q := by
  induction v with
  | initial => exact .initial
  | @step i n q b z r v g d ih =>
    have f := Nat.le_trans (Nat.le_of_lt (schedule d)) l
    have prev := ih f
    have cmd : look y (attempt q) i n=some b := by
      rw [look,←m _ _ _ (.inl ⟨_,v,rfl⟩) f];exact g
    refine .step prev cmd ?_
    have t := Online.atStart P w i
    rw [←(valid e v).2.1] at t
    have a := (follows t (attempt q)).symm.trans g
    obtain ⟨d',u,j⟩ := List.exists_cons_of_ne_nil
      (show line P w i≠[] by intro h;rw [h] at a;contradiction)
    rw [j] at t
    rw [j,List.head?_cons] at a
    cases a
    have helper {a : Word} {q r : Memo} {z : Nat} (m0 : slot P i b=a)
        (p : Visit P (seed w) init i n q) (g : look (seed w) (attempt q) i n=some b)
        (d : Move (seed w) i n b q a z r) (l : instant (i+1) z (attempt r)≤T) :
        Move y i n b q a z r := by
      cases d with
      | bare => exact .bare
      | known => exact .known
      | learn u s =>
        have a := (during t u s).2.2
        exact .learn u (replaySurvey m s (.first p g (m0.symm ▸ u))
          (Nat.le_trans (Nat.le_of_lt a) l))
    exact helper rfl v g d l

theorem causal (e : start w init) {a : Int}
    (s : Output P (seed w) init T a) (m : Matches P init (seed w) y T) :
    Output P y init T a := by
  obtain ⟨i,n,q,v,h,rfl,rfl⟩ := selectedCell e s
  have z := m i n (attempt q) (.inl ⟨q,v,rfl⟩) (Nat.le_refl _)
  exact ⟨⟨i,n,q,replayVisit e m v (Nat.le_refl _),rfl,rfl⟩,(congrArg Prod.snd z).symm.trans s.2⟩

end Rule30.TrackChime.Frost.Flight.Point
