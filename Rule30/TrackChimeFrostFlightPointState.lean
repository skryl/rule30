import Rule30.TrackChimeFrostFlightPointMemo

/-! Control from sparse raw appointments. The tape, its
absolute age and all symbol trajectories are proof witnesses.
The observer gets the cyclic table and an optional initial spacing. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

inductive Visit (P : CTS.Program) (x : Row) (init : Memo) : Nat → Nat → Memo → Prop
  | initial : Visit P x init 0 0 init
  | step {i n q b y r} :
      Visit P x init i n q → look x (attempt q) i n=some b →
      Move x i n b q (slot P i b) y r → Visit P x init (i+1) y r

def start (w : Word) (init : Memo) := stores (8^w.length) init

variable {P : CTS.Program} {w : Word} {i n : Nat} {q init : Memo}

theorem emptyStart (w : Word) : start w none := .inl rfl
theorem sizeStart (w : Word) : start w (some (8^w.length)) := .inr rfl

theorem valid (e : start w init) (s : Visit P (seed w) init i n q) :
    Online.Good P w i ∧ n=Online.start P w i ∧ stores (spacing P w i) q := by
  induction s with
  | initial =>
    refine ⟨Online.initial _ _,(immediate _ _).symm,?_⟩
    simpa [spacing,Drum.tail,unitAt,show line P w 0=w from rfl] using e
  | @step i n q b y r s l mv ih =>
    obtain ⟨a,rfl,d⟩ := ih
    have g := Online.atStart P w i
    rw [follows g] at l
    have z : line P w i≠[] := by intro v;rw [v] at l;contradiction
    refine ⟨Online.advance _ _ _ a z,?_⟩
    rw [selected P w i l,periodStep P w i l]
    obtain ⟨d',u,v⟩ := List.exists_cons_of_ne_nil z
    rw [spacing,v] at d ⊢
    rw [v,List.head?_cons] at l
    cases l
    rw [v] at g
    exact exactMove g d mv

theorem step (e : start w init) (s : Visit P (seed w) init i n q)
    (l : line P w i≠[]) :
    ∃y r,Visit P (seed w) init (i+1) y r := by
  obtain ⟨_,rfl,k⟩ := valid e s
  have g := Online.atStart P w i
  obtain ⟨b,u,z⟩ := List.exists_cons_of_ne_nil l
  have p : look (seed w) (attempt q) i (Online.start P w i)=some b := by
    rw [follows g,z];rfl
  rw [z] at g
  obtain ⟨_,_,v⟩ := total g q (slot P i b)
  exact ⟨_,_,.step s p v⟩

theorem stays {x : Row} (s : Visit P x init i n q) (h : init≠none) : q≠none := by
  induction s with
  | initial => exact h
  | step _ _ m ih => exact (held m ih).1

theorem blank {x : Row} {b : Bool} {a : Word} {y : Nat} {r : Memo}
    (h : Move x i n b q a y r) : r=none ↔ q=none ∧ a=[] := by
  cases h with
  | bare => simp
  | known => simp
  | learn e _ => simp [e]

theorem determined {m : Nat} {r : Memo} (e : start w init)
    (s : Visit P (seed w) init i n q) (v : Visit P (seed w) init i m r) :
    n=m ∧ q=r := by
  have a := (valid e s).2.1
  have z := (valid e v).2.1
  refine ⟨a.trans z.symm,?_⟩
  induction s generalizing r m with
  | initial => cases v;rfl
  | @step i n q b y r s l mv ih =>
    cases v with
    | @step _ t g c _ j u h d =>
      have n' := (valid e s).2.1.trans (valid e u).2.1.symm
      have q' := ih u (valid e s).2.1 (valid e u).2.1
      subst t g
      rw [l] at h;cases h
      have f := (blank mv).trans (blank d).symm
      have q1 := (valid e (.step s l mv)).2.2
      have q2 := (valid e (.step s l d)).2.2
      rcases q1 with g|g
      · exact g.trans (f.mp g).symm
      rcases q2 with k|k
      · exact (f.mpr k).trans k.symm
      exact g.trans k.symm

end Rule30.TrackChime.Frost.Flight.Point
