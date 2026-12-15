import Rule30.ForwardLoomTollReader

/-! The actual positive Queue durations are unchanged by the
correction. All earlier ticks remain free of the marker. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Sieve (Fits raw program State beginAt stamp Mark Reaches)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

def reached (w : Bits) (i : Nat) := run (code.row w) (stamp w i)

variable {d i : Nat} {u v : Bits} {b : Bool}

theorem heard (h : Fits d u v) :
    Elm.alarm (run (code.row (raw d u v b))) ↔ Reaches (beginAt d u v b) := by
  rw [installed h b,(report h b).1.1,Sieve.source h]
  exact Sieve.result h

theorem detected (h : Fits d u v) :
    Elm.detector.eventually (code.row (raw d u v b)) ↔ Reaches (beginAt d u v b) := by
  rw [installed h b,Sieve.source h]
  exact (report h b).1.2.1.trans (Sieve.result h)

theorem arrival (h : Fits d u v) : Sieve.time d u v<clock d := by
  have f (x y z n k : Nat) (e : x+y=z) (l : y=price n+64*k) : x<z := by
    unfold price at l
    omega
  exact f _ _ _ _ _ (balance h).1 (balance h).2

theorem before (d : Nat) : clock d<Elm.date (date d)-40 := by
  unfold Elm.date date Sieve.Gate.date;omega

theorem quiet (h : Fits d u v) (a : Sieve.path (raw d u v b) i) {t : Nat}
    (l : t<stamp (raw d u v b) i) : ¬Elm.detector.fires (run (code.row (raw d u v b)) t) := by
  intro f
  have g := (Sieve.source h).mp ((detected h).mp ⟨_,f⟩)
  have z := Sieve.early h g a
  have r := arrival h
  have q := before d
  have k := ((report h b).2 ((Sieve.result h).mpr g)).1 t (by omega)
  rw [installed h b] at f
  exact (by omega : t≠Elm.date (date d)-40) (k.mp f)

theorem promised (h : Fits d u v) (a : Sieve.path (raw d u v b) i)
    (f : Mark (state program (raw d u v b) i)) : Elm.detector.eventually (reached (raw d u v b) i) := by
  have g : Sieve.Accept u v b := (Sieve.source h).mp ⟨_,f⟩
  let r := Elm.date (date d)-40
  have k := ((report h b).2 ((Sieve.result h).mpr g)).1 r (Nat.le_refl _)
  have e := Sieve.early h g a
  have l := arrival h
  have z := before d
  refine ⟨r-stamp (raw d u v b) i,?_⟩
  rw [reached,installed h b,←run_add,Nat.add_sub_of_le (by unfold r;omega)]
  exact k.mpr rfl

inductive Rel : State → Row → Prop where
  | atStep (d : Nat) (u v : Bits) (b : Bool) (i : Nat)
      (h : Fits d u v) (a : Sieve.path (raw d u v b) i) :
      Rel (state program (raw d u v b) i) (reached (raw d u v b) i)

def simulation : Simulation (@CTS.next program) Mark Elm.detector where
  Rel := Rel
  finish := by
    intro s x r f
    cases r with
    | atStep _ _ _ _ _ h a => exact promised h a f
  advance := by
    intro s x r f
    cases r with
    | atStep d u v b i h a =>
      have z : Sieve.path (raw d u v b) (i+1) := by
        intro j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
        · exact a _ e
        exact f
      have g := Sieve.before h z (Nat.lt_succ_self i)
      refine ⟨stamp (raw d u v b) (i+1)-stamp (raw d u v b) i,by omega,?_,?_⟩
      · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
        exact Rel.atStep _ _ _ _ _ h z
      intro t l
      rw [reached,←run_add]
      exact quiet h z (by omega)

theorem initialized (h : Fits d u v) (b : Bool) :
    simulation.Rel (beginAt d u v b) (code.row (raw d u v b)) := by
  have e (w : Bits) : reached w 0=code.row w := by
    simp [reached,stamp,Focus.Path.elapsed,state,CTS.initial,iterateSource,run]
  rw [←e]
  exact Rel.atStep d u v b 0 h (by intro _ l;omega)

end Rule30.ForwardLoom.Toll
