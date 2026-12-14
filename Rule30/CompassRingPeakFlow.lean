import Rule30.CompassRingPeakLetter

/-!
A streaming observer stores the preceding record's five-site
residue and a state of its choice. Only the depth of the longest
blank run so far needs to grow when the state space is finite.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)
open Pulse (Word)

variable {S : Type} {step : S → Bool → S} {init i k : S}
  {x : Row} {t u v : Nat} {w : Word}

inductive Flow (step : S → Bool → S) (init : S) (x : Row) : Nat → S → Prop
  | start : Flow step init x 0 init
  | skip {t u k} : Flow step init x t k → Link x t u →
      emit x t u=none → Flow step init x u k
  | feed {t u k b} : Flow step init x t k → Link x t u →
      emit x t u=some (some b) → Flow step init x u (step k b)

def alarm (step : S → Bool → S) (init : S) (flag : S → Prop) (x : Row) (u : Nat) :=
  ∃ t k, Flow step init x t k ∧ Link x t u ∧ emit x t u=some none ∧ flag k

theorem Link.previous (a : Link x t u) (b : Link x v u) : t=v := by
  rcases Nat.lt_trichotomy t v with h|h|h
  · exact False.elim (a.next _ h b.before b.first)
  · exact h
  exact False.elim (b.next _ h a.before a.first)

theorem Flow.atCrest (a : Flow step init x t k) : crest x t := by
  cases a with
  | start => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | skip _ a _ | feed _ a _ => exact a.last

theorem Flow.unique (a : Flow step init x t i) (b : Flow step init x t k) : i=k := by
  induction a generalizing k with
  | start =>
    cases b with
    | start => rfl
    | skip _ a _ | feed _ a _ => exact False.elim (Nat.not_lt_zero _ a.before)
  | skip _ a p ih =>
    cases b with
    | start => exact False.elim (Nat.not_lt_zero _ a.before)
    | skip g b _ =>
      cases a.previous b
      exact ih g
    | feed _ b q =>
      cases a.previous b
      rw [p] at q
      contradiction
  | feed _ a p ih =>
    cases b with
    | start => exact False.elim (Nat.not_lt_zero _ a.before)
    | skip _ b q =>
      cases a.previous b
      rw [p] at q
      contradiction
    | feed g b q =>
      cases a.previous b
      rw [p] at q
      cases Option.some.inj (Option.some.inj q)
      rw [ih g]

theorem later (w : Word) {t : Nat} (a : crest (code.row w) t) :
    ∃ u, Link (code.row w) t u := by
  rw [encoded,row] at a ⊢
  exact ⟨_,following (start w) a⟩

theorem pass {t j : Nat} (a : Flow step init (code.row w) t k)
    (lo : whenAt w j<t) (hi : t≤whenAt w (j+1)) :
    Flow step init (code.row w) (whenAt w (j+1)) k := by
  by_cases z : t=whenAt w (j+1)
  · rwa [←z]
  obtain ⟨u,g⟩ := later _ a.atCrest
  have v : emit (code.row w) t u=none := by
    cases h : emit (code.row w) t u with
    | none => rfl
    | some b =>
      obtain ⟨i,_,rfl,_,_⟩ := (content g).mp h
      have : i<j+1 := (ordered w).mp (by omega)
      have := (ordered w).mp lo
      omega
  have p : u≤whenAt w (j+1) := by
    apply Nat.le_of_not_lt
    exact fun d => g.next _ (by omega) d (pair w _).first
  exact pass (.skip a g v) (Nat.lt_trans lo g.before) p
termination_by whenAt w (j+1)-t
decreasing_by have := g.before;omega

theorem loaded (step : S → Bool → S) (init : S) (w : Word) {j : Nat} (h : j≤w.length) :
    Flow step init (code.row w) (whenAt w j) ((w.take j).foldl step init) := by
  induction j with
  | zero =>
    rw [opening]
    exact .start
  | succ j ih =>
    have a : j<w.length := h
    have z : emit (code.row w) (whenAt w j) (announce w j)=some (some w[j]) := by
      rw [letter,if_pos (Nat.le_of_lt a),←List.getElem_cons_drop_succ_eq_drop a]
      rfl
    rw [List.take_succ_eq_append_getElem a,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact pass (.feed (ih (Nat.le_of_lt a)) (pair w j) z) (pair w j).before (delivered w j)

theorem finished (step : S → Bool → S) (init : S) (flag : S → Prop) (w : Word) (u : Nat) :
    alarm step init flag (code.row w) u ↔
      u=announce w w.length ∧ flag (w.foldl step init) := by
  have a := loaded step init w (Nat.le_refl _)
  rw [List.take_length] at a
  have b := (@terminal w _ _).mpr ⟨rfl,rfl⟩
  constructor
  · rintro ⟨t,k,g,p,e,h⟩
    obtain ⟨rfl,rfl⟩ := terminal.mp ⟨p,e⟩
    rw [g.unique a] at h
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨_,_,a,b.1,b.2,h⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
