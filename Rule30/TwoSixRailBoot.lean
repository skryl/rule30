import Rule30.TwoSixRailWindow

/-!
The same patch supports both the invariant source record and the
live append-only arithmetic tape. Its initial raw alignment is the
first matching phase. All subsequent steps run the original writer.
-/
namespace Rule30.Two.Six.Rail
open Ray (Table)
open Ray.Field (Board)
open Log (history dispatch raw payload)
open Arithmetic (Agree)

def before (w : List Bool) :=
  Transit.Front.find (install w).row 1 (install w).tap 0 0 (tape w) w.length

def boot (w : List Bool) := (install w).after (before w)

theorem loaded (w : List Bool) : before w<2^w.length ∧
    ∀ i (l : i<w.length), (boot w).read i=w[i] := by
  obtain ⟨l,g⟩ := (calibrated w).rays.finds 0 0 w.length (tape w)
  refine ⟨l,?_⟩
  intro i b
  have h := g _ b
  simp only [Transit.Front.sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add,tape,
      List.getElem?_eq_getElem b,Option.getD_some] at h
  rw [boot,Board.read,(calibrated w).stable]
  exact h

theorem first (w : List Bool) (t : Nat)
    (h : Agree w.length ((install w).after t).read (tape w)) : before w≤t := by
  by_cases b : t<2^w.length
  · apply Nat.le_of_eq
    apply (calibrated w).rays.unique b
    intro i l
    have a := h i l
    rw [Board.read,(calibrated w).stable] at a
    simp only [Transit.Front.sample,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    exact a
  exact Nat.le_trans (Nat.le_of_lt (loaded w).1) (by omega)

variable {m : Nat} (p : Table m) (c : Ray.State m)

theorem starts :
    Log.Holds (boot (Log.input p c)) (Ray.ROM.length m) (raw (Finite.initial c)) := by
  have e := (Pilot.aligned_read (p:=p) (c:=c) (loaded (Log.input p c)).2).2
  have a := Pilot.full p c
  refine ⟨(calibrated _).after _,a.symbols,?_,?_⟩
  · intro j u
    exact (e j (by omega)).trans (a.word _ u)
  exact (e _ (Nat.le_refl _)).trans a.endAt

theorem live : Log.Loaded (boot (Log.input p c)) p (Finite.initial c) :=
  ⟨(Pilot.aligned_read (p:=p) (c:=c) (loaded (Log.input p c)).2).1,
    Log.valid.initial c,[],Log.closed.empty,starts p c⟩

def date (n : Nat) := before (Log.input p c)+Log.time (boot (Log.input p c)) n

theorem later (n : Nat) : date p c n<date p c (n+1) :=
  Nat.add_lt_add_left ((live p c).later n) _

theorem orbit (n : Nat) :
    (install (Log.input p c)).after (date p c n)=iterateSource dispatch (boot (Log.input p c)) n := by
  rw [(live p c).physical,date,←Log.after_add]
  rfl

theorem written (n : Nat) :
    payload ((install (Log.input p c)).after (date p c n)) (Ray.ROM.length m)=
      history p (Finite.initial c) n := by
  rw [orbit]
  induction n with
  | zero => exact (starts p c).read
  | succ n ih =>
    have f := ((live p c).trajectory n).sent.result.read
    rw [Log.next_step,f,ih,history,Log.next_step]

theorem held (n : Nat) :
    Log.Holds ((install (Log.input p c)).after (date p c n)) (Ray.ROM.length m)
      (history p (Finite.initial c) n) := by
  have a := (live p c).trajectory n
  rw [←orbit] at a
  obtain ⟨xs,_,h⟩ := a.data.old
  rw [←written,h.read]
  exact h

end Rule30.Two.Six.Rail
