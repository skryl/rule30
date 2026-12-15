import Rule30.DoubleRelayFixed

/-!
The same 21-label instruction table and the same fixed detector.
A simulated step now includes any unused physical records before
its active digit. The waits depend on the chosen placement.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At flow)
open Window (alarm)

variable {m i : Nat} {x : Row} {k : Part} {q : Bool} {s : State}

inductive Live (m : Nat) : State → Row → Prop
  | active {k : Part} {q i x} (e : i<k.steps) (h : Padded m x (k.suffix i) (k.gate q i)) :
      Live m (k.during q i) x
  | settled {x q} (e : alarm.eventually x ↔ q=true) : Live m (final q) x

theorem start (h : Padded m x k.tape q) : Live m (k.start q) x := by
  rw [k.split] at h
  exact .active k.nonempty h

theorem out (h : Padded m x (k.suffix k.steps) (k.gate q k.steps)) :
    Live m (k.next q) x := by
  rw [Part.suffix,Part.gate,←k.length,List.drop_length,List.nil_append,List.take_length,k.change,
    Part.rest] at h
  rw [Part.next]
  cases e : k.resume with
  | some j => rw [e] at h;exact start (k:=j) h
  | none => rw [e] at h;exact .settled h.result

theorem Live.finish (h : Live m s x) (e : stopped table s) : alarm.eventually x := by
  cases h with
  | active l _ => exact False.elim (Part.running _ _ l e)
  | @settled x q a => cases q with
    | true => exact a.mpr rfl
    | false => cases e

theorem Live.advance (h : Live m s x) (e : ¬stopped table s) :
    ∃ t : Nat, 0<t ∧ Live m (step table s) (run x t) ∧
      ∀ j<t, ¬alarm.fires (run x j) := by
  cases h with
  | @active k q i x l h =>
    have d : i<k.block.length := by rwa [k.length]
    rw [Part.suffix,List.drop_eq_getElem_cons d,List.cons_append] at h
    obtain ⟨t,p,a,b⟩ := h.advance
    have g : Padded m (run x t) (k.suffix (i+1)) (k.gate q (i+1)) := by
      rw [Part.gate,List.take_add_one,List.getElem?_eq_getElem d,Option.toList_some,joined,flow,flow]
      exact a
    rw [Part.one]
    refine ⟨t,p,?_,b⟩
    by_cases r : i+1=k.steps
    · rw [r] at g;rw [r,k.complete];exact Fixed.out g
    exact .active (by omega) g
  | @settled x q a =>
    cases q with
    | true => exact False.elim (e rfl)
    | false =>
      have off : ¬alarm.eventually x := by rw [a];decide
      refine ⟨1,by decide,Live.settled (q:=false) ?_,fun j _ b => off ⟨j,b⟩⟩
      apply iff_of_false _ (by decide)
      rintro ⟨t,v⟩
      exact off ⟨1+t,by rw [run_add];exact v⟩

def sim : Realizes table alarm where
  Rel s x := ∃ m, Live m s x
  finish := by rintro s x ⟨m,h⟩ e;exact h.finish e
  advance := by
    rintro s x ⟨m,h⟩ e
    obtain ⟨t,p,a,b⟩ := h.advance e
    exact ⟨t,p,⟨m,a⟩,b⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
