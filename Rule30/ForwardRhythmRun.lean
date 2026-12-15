import Rule30.ForwardRhythmEvent

/-!
The possible extra zero consumes no output. Only the stop contact
can follow it. There is accordingly no spurious visit to the next
marked instruction when the tape is already empty.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data)
open CTS (Program Config next halted)
open ForwardSlice (Device device)

inductive Reports (d : Nat) (D : Device) (k : Kind) : State → Prop
  | hear {s} : Event d k s → Reports d D k s
  | follow {s t} : Command d D s t → Reports d D k t → Reports d D k s

variable {p : Program} {d n O : Nat} {c : Config p} {s : State} {k : Kind}

theorem ended {e : Hit} (r : Read d s.front s.carry e) (g : e.bit=none) (D : Device) :
    Reports d D k s ↔ Event d k s := by
  constructor
  · intro f
    cases f with
    | hear h => exact h
    | follow h _ =>
      obtain ⟨_,_,m,i,_⟩ := h
      obtain rfl := r.unique m
      rw [g] at i
      contradiction
  exact .hear

theorem Live.final (h : Live O n s c) (g : halted c) (k : Kind) :
    Reports (data p).length (device p) k s ↔ want k c := by
  obtain ⟨t,e,u,r,b,j,_⟩ := h.atEnd g
  have z : Reports (data p).length (device p) k t ↔ want k c := by
    rw [ended r b,Events r]
    cases k <;> simp [want,g,b,j,show c.tape=[] from g]
  constructor
  · intro l
    cases l with
    | hear m => exact False.elim (h.beforeEnd g k m)
    | follow i o =>
      obtain rfl := u.unique i
      exact z.mp o
  intro i
  exact .follow u (z.mpr i)

theorem sound (h : Live O n s c) (g : Reports (data p).length (device p) k s) :
    Halts next (want k) c := by
  induction g generalizing n c with
  | hear m =>
    by_cases i : halted c
    · exact False.elim (h.beforeEnd i k m)
    exact ⟨0,(h.event i k).mp m⟩
  | follow u v ih =>
    by_cases i : halted c
    · exact ⟨0,(h.final i k).mp (.follow u v)⟩
    obtain ⟨t,j⟩ := ih (h.advance i u)
    exact ⟨t+1,j⟩

theorem complete (h : Live O n s c) (g : Halts next (want k) c) :
    Reports (data p).length (device p) k s := by
  obtain ⟨t,i⟩ := g
  induction t generalizing n s c with
  | zero =>
    by_cases u : halted c
    · exact (h.final u k).mpr i
    exact .hear ((h.event u k).mpr i)
  | succ t ih =>
    rw [iterateSource] at i
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at i
      exact ih h i
    obtain ⟨y,m,v⟩ := h.step e
    exact .follow m (ih v i)

end Rule30.ForwardRhythm
