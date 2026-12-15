import Rule30.ForwardLoomMedianVeto

/-! Positive chronological Queue durations for all simulated
commands. The detector is silent on every intervening tick. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

def path (w : Bits) (i : Nat) := ∀ j<i,¬Mark (state program w j)
def reached (w : Bits) (i : Nat) := run (code.row w) (stamp w i)

variable {d i j : Nat} {u v : Bits}

theorem access (h : Fits d u v) (e : u.count true=v.count true) (a : path (raw d u v) i) :
    i≤index d := by
  apply Nat.le_of_not_gt
  intro l
  exact a _ l ((accepted h).mpr e)

theorem unbroken (h : Fits d u v) (a : path (raw d u v) i) :
    Focus.Path.live program (raw d u v) i := by
  intro j l
  by_cases g : u.count true=v.count true
  · exact live h (by have := access h g a;omega)
  exact (denied h g j).2

theorem increasing (h : Fits d u v) (a : path (raw d u v) i) (l : j<i) :
    stamp (raw d u v) j<stamp (raw d u v) i :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded h) (entry h)
    (unbroken h a) l) (period ▸ (Focus.Path.seed program).positive)

theorem quiet (h : Fits d u v) (a : path (raw d u v) i) {t : Nat}
    (l : t<stamp (raw d u v) i) : ¬Elm.detector.fires (run (code.row (raw d u v)) t) := by
  intro f
  have g := (source h).mp ((detected h).mp ⟨_,f⟩)
  have e : stamp (raw d u v) i≤stamp (raw d u v) (index d) := by
    rcases Nat.lt_or_eq_of_le (access h g a) with q|rfl
    · exact Nat.le_of_lt (increasing h (walk h).2 q)
    exact Nat.le_refl _
  have z := before h
  have k := ((report h).2 (decide_eq_true g)).1 t (by omega)
  exact (by omega : t≠Elm.date (date d)-40) (k.mp f)

theorem promised (h : Fits d u v) (a : path (raw d u v) i)
    (f : Mark (state program (raw d u v) i)) : Elm.detector.eventually (reached (raw d u v) i) := by
  have g := (source h).mp ⟨_,f⟩
  have l : i=index d := Nat.le_antisymm (access h g a) (Nat.le_of_not_gt fun r => (walk h).2 _ r f)
  let r := Elm.date (date d)-40
  have k := ((report h).2 (decide_eq_true g)).1 r (Nat.le_refl _)
  have z := before h
  subst i
  refine ⟨r-stamp (raw d u v) (index d),?_⟩
  rw [reached,←run_add,Nat.add_sub_of_le (by unfold r;omega)]
  exact k.mpr rfl

inductive Rel : State → Row → Prop where
  | atStep (d : Nat) (u v : Bits) (i : Nat)
      (h : Fits d u v) (a : path (raw d u v) i) :
      Rel (state program (raw d u v) i) (reached (raw d u v) i)

def simulation : Simulation (@CTS.next program) Mark Elm.detector where
  Rel := Rel
  finish := by
    intro s x r f
    cases r with
    | atStep _ _ _ _ h a => exact promised h a f
  advance := by
    intro s x r f
    cases r with
    | atStep d u v i h a =>
      have z : path (raw d u v) (i+1) := by
        intro j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
        · exact a _ e
        exact f
      have g := increasing h z (Nat.lt_succ_self i)
      refine ⟨stamp (raw d u v) (i+1)-stamp (raw d u v) i,by omega,?_,?_⟩
      · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
        exact Rel.atStep _ _ _ _ h z
      intro t l
      rw [reached,←run_add]
      exact quiet h z (by omega)

theorem initialized (h : Fits d u v) :
    simulation.Rel (beginAt d u v) (code.row (raw d u v)) := by
  have e (w : Bits) : reached w 0=code.row w := by
    simp [reached,stamp,elapsed,state,CTS.initial,iterateSource,run]
  rw [←e]
  exact Rel.atStep d u v 0 h (by intro _ l;omega)

end Rule30.ForwardLoom.Median
