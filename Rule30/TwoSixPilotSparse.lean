import Rule30.TwoSixPilotSlice

/-!
The pilot supplies the trusted root, initial width and program.
At every later tick the sparse reader's answer is sound, including
during all intermediate writes. At each true halting checkpoint
the required digit prefixes and labels are available.
-/
namespace Rule30.Two.Six.Pilot.Cone
open Ray (Label Table)
open Ray.Field (Board)
open Log (Entry raw valid history)

variable {m t i n : Nat} {p : Table m} {w : Word} {a : Entry m}

theorem history_cons (p : Table m) (a : Entry m) (n : Nat) :
    history p a (n+1)=raw a++history p (Finite.step p a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,ih,history,List.append_assoc]
    rfl

theorem empty {l : Nat} (h : Placed w i [7]) : scan m w i l t=[] := by
  have z : w i=7 := h 0 (by decide)
  cases t with
  | zero => rfl
  | succ k => rw [scan,if_neg (by omega)]

theorem complete (h : Placed w i (history p a n++[7])) (l : n<t) (g : valid a)
    (e : Finite.stopped p (iterateSource (Finite.step p) a n)) :
    ∃ xs k, scan m w i a.2.length t=Finite.view a::xs ∧
      check p (Finite.view a) xs=some k := by
  induction n generalizing t a i with
  | zero =>
    rw [history] at h
    cases t with
    | zero => omega
    | succ t =>
      refine ⟨[],0,?_,?_⟩
      · rw [h.left.scan g,empty h.right]
      rw [check,if_pos (show p (Finite.view a).pc=.halt from e)]
  | succ n ih =>
    rw [history_cons,List.append_assoc] at h
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨ys,k,r,u⟩ := ih h.right (show n<t by omega) (g.step p) e
      have d : (Finite.step p a).2.length=a.2.length+1 := by simp only [Finite.step,Six.length]
      rw [d] at r
      refine ⟨Finite.view (Finite.step p a)::ys,need p (Finite.view a) k,?_,?_⟩
      · rw [h.left.scan g,r]
      rw [check,u]
      simp only [Finite.tick, (agrees_iff ..).mpr (Near.refl _ _),if_true]

def inspect (s : Board) :=
  let m := arity s
  let p := Ray.ROM.decode (read s) m
  let a := original s m
  accepts p (Finite.view a) (scan m (Log.cell s (Ray.ROM.length m)) 0 a.2.length s.width)

def observe (v : List Bool) := inspect (Log.unpack v)

variable (p) (c : Ray.State m)

theorem computed (t : Nat) :
    let s := (board p c).after t
    inspect s=accepts p (encode c)
      (scan m (Log.cell s (Ray.ROM.length m)) 0 (Finite.initial c).2.length s.width) := by
  dsimp only
  rw [inspect,number]
  simp only [program,source,Finite.read]

theorem sound_at (t : Nat) {v : List Bool}
    (g : Log.support (run (encoder.row (Log.input p c)) t) v) (h : observe v=true) :
    Halts (Two.step p) (Two.stopped p) c := by
  rw [Log.unique_support g (ends p c t),observe,
    Log.unpack_strip ((calibrated_board p c).after _),computed] at h
  exact (Six.equivalent p c).mpr (accepted h)

theorem held (n : Nat) :
    Log.Holds ((board p c).after (date p c n)) (Ray.ROM.length m)
      (history p (Finite.initial c) n) := by
  have a := (ready p c).trajectory n
  rw [←orbit] at a
  obtain ⟨xs,_,h⟩ := a.data.old
  rw [←written,h.read]
  exact h

theorem stamped (n : Nat) :
    Placed (Log.cell ((board p c).after (date p c n)) (Ray.ROM.length m)) 0
      (history p (Finite.initial c) n++[7]) := by
  let xs := history p (Finite.initial c) n
  have h := held p c n
  intro j l
  rw [Nat.zero_add]
  by_cases b : j<xs.length
  · rw [List.getElem_append_left b,h.word j b]
  have y : j=xs.length := by
    rw [List.length_append,List.length_singleton] at l
    unfold xs at *;omega
  subst j
  rw [h.endAt,List.getElem_append_right (Nat.le_refl _)]
  simp only [xs,Nat.sub_self,List.getElem_cons_zero]

theorem complete_at (n : Nat)
    (e : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) n)) :
    observe (Log.strip ((board p c).after (date p c n)))=true := by
  have f : n<((board p c).after (date p c n)).width := by
    have u := (ready p c).later
    have v : ∀ j, j≤Log.time (boot p c) j := by
      intro j
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => have := u j;omega
    have := v n
    have := (delays p c).1
    simp only [Board.after,date];omega
  obtain ⟨xs,k,a,b⟩ := complete (stamped p c n) f (Log.valid.initial c) e
  rw [observe,Log.unpack_strip ((calibrated_board p c).after _),computed,a,
    ←Finite.read,accepts,b]
  exact (agrees_iff ..).mpr (Near.refl _ _)

theorem single_row :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, Log.support (run (encoder.row (Log.input p c)) t) v ∧ observe v=true := by
  constructor
  · intro a
    obtain ⟨k,e⟩ := (Finite.equivalent p c).mp a
    exact ⟨_,_,ends p c (date p c k),complete_at p c k e⟩
  rintro ⟨t,v,g,a⟩
  exact sound_at p c t g a

end Rule30.Two.Six.Pilot.Cone
