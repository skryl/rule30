import Rule30.ForwardLoomSieveTrace

/-! The real Queue durations certify a positive number of ticks
for each command. The stationary alarm occurs only after the
first marked command, or remains absent on an infinite run. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state live seed)

def stamp (w : Bits) (j : Nat) := (seed program).P*elapsed program w j
def path (w : Bits) (i : Nat) := ∀ j<i,¬Mark (state program w j)
def reached (w : Bits) (i : Nat) := run (code.row w) (stamp w i)

variable {d i j : Nat} {u v : Bits} {b : Bool}

theorem access (h : Fits d u v) (e : Accept u v b) (a : path (raw d u v b) i) :
    i≤index d := by
  apply Nat.le_of_not_gt
  intro l
  exact a _ l (by rw [(real h e).1];exact mark)

theorem unbroken (h : Fits d u v) (a : path (raw d u v b) i) :
    live program (raw d u v b) i := by
  by_cases g : Accept u v b
  · exact fun j l => (firstMarked h g).2.2.2.2 j (by have := access h g a;omega)
  exact (continuing h g).2.2 i

theorem before (h : Fits d u v) (a : path (raw d u v b) i) (l : j<i) :
    stamp (raw d u v b) j<stamp (raw d u v b) i :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded d u v b) (entry d u v b)
    (unbroken h a) l) (seed program).positive

theorem onTime (h : Fits d u v) (g : Accept u v b) :
    stamp (raw d u v b) (index d)=time d u v := by
  rw [stamp,(real h g).2]
  rfl

theorem early (h : Fits d u v) (g : Accept u v b) (a : path (raw d u v b) i) :
    stamp (raw d u v b) i≤time d u v := by
  rw [←onTime h g]
  rcases Nat.lt_or_eq_of_le (access h g a) with l|rfl
  · exact Nat.le_of_lt (before h (walk h g).2 l)
  exact Nat.le_refl _

theorem after (d : Nat) (u v : Bits) :
    time d u v<Elm.date (date d u v)-40 := by
  unfold Elm.date date Gate.date
  omega

theorem quiet (h : Fits d u v) (a : path (raw d u v b) i) {t : Nat}
    (l : t<stamp (raw d u v b) i) : ¬Elm.detector.fires (run (code.row (raw d u v b)) t) := by
  rw [installed h b]
  intro f
  have g := (source h).mp ((instantaneous h).mp ⟨_,f⟩)
  have z := early h g a
  have q := after d u v
  have k := ((alarm h b).2 ((result h).mpr g)).1 t (by omega)
  exact (by omega : t≠Elm.date (date d u v)-40) (k.mp f)

theorem promised (h : Fits d u v) (a : path (raw d u v b) i)
    (f : Mark (state program (raw d u v b) i)) :
    Elm.detector.eventually (reached (raw d u v b) i) := by
  have g : Accept u v b := (source h).mp ⟨_,f⟩
  let r := Elm.date (date d u v)-40
  have k := ((alarm h b).2 ((result h).mpr g)).1 r (Nat.le_refl _)
  have e := early h g a
  have z := after d u v
  refine ⟨r-stamp (raw d u v b) i,?_⟩
  rw [reached,installed h b,←run_add,Nat.add_sub_of_le (by unfold r;omega)]
  exact k.mpr rfl

inductive Rel : State → Row → Prop where
  | atStep (d : Nat) (u v : Bits) (b : Bool) (i : Nat)
      (h : Fits d u v) (a : path (raw d u v b) i) :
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
      have z : path (raw d u v b) (i+1) := by
        intro j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
        · exact a _ e
        exact f
      have g := before h z (Nat.lt_succ_self i)
      refine ⟨stamp (raw d u v b) (i+1)-stamp (raw d u v b) i,by omega,?_,?_⟩
      · rw [reached,←run_add,Nat.add_sub_of_le (by omega),←Focus.Path.successor]
        exact Rel.atStep _ _ _ _ _ h z
      intro t l
      rw [reached,←run_add]
      exact quiet h z (by omega)

theorem initialized (h : Fits d u v) (b : Bool) :
    simulation.Rel (beginAt d u v b) (code.row (raw d u v b)) := by
  have e (w : Bits) : reached w 0=code.row w := by
    simp [reached,stamp,elapsed,state,CTS.initial,iterateSource,run]
  rw [←e]
  exact Rel.atStep d u v b 0 h (by intro _ l;omega)

end Rule30.ForwardLoom.Sieve
