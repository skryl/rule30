import Rule30.ForwardRhythmCommand

/-!
There are two ways to recognize empty. A controller with an
equality wire between selected sensors detects it as soon as the
front reaches the write marker. Without that wire, waiting for
the two comparisons on the new ray gives the same verdict.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data)
open CTS (Program Config halted)
open ForwardSlice (device)
open ForwardBounce (level)
open ForwardEdge (ray)

inductive Kind
  | touch
  | echo
  | mark (j : Nat)

def want {p : Program} (k : Kind) (c : Config p) :=
  match k with
  | .touch | .echo => halted c
  | .mark j => c.phase.val=j ∧ c.tape.head?=some true

def Event (d : Nat) (k : Kind) (s : State) :=
  match k with
  | .touch => ∃ z, Seek s.front z ∧ ray z=ray s.marker.port
  | .echo => ∃ e, Read d s.front s.carry e ∧ e.bit=none
  | .mark j => s.slot=j ∧ ∃ e, Read d s.front s.carry e ∧ e.bit=some true

variable {p : Program} {d n O : Nat} {s t : State} {e : Hit} {c : Config p} {k : Kind}

theorem Events (h : Read d s.front s.carry e) (k : Kind) :
    Event d k s ↔ match k with
      | .touch => ray e.port=ray s.marker.port
      | .echo => e.bit=none
      | .mark j => s.slot=j ∧ e.bit=some true := by
  cases k with
  | touch =>
    constructor
    · rintro ⟨_,u,v⟩
      rw [h.1.unique u]
      exact v
    exact fun v => ⟨_,h.1,v⟩
  | echo =>
    constructor
    · rintro ⟨_,u,v⟩
      rw [h.unique u]
      exact v
    exact fun v => ⟨_,h,v⟩
  | mark j =>
    constructor
    · rintro ⟨i,_,u,v⟩
      rw [h.unique u]
      exact ⟨i,v⟩
    exact fun v => ⟨v.1,_,h,v.2⟩

theorem Live.event (h : Live O n s c) (g : ¬halted c) (k : Kind) :
    Event (data p).length k s ↔ want k c := by
  obtain ⟨e,r,u,l⟩ := h.sense
  rw [Events r]
  have a : ray e.port≠ray s.marker.port := by omega
  cases k with
  | touch | echo => simp [want,a,u,g]
  | mark j =>
    cases b : c.tape with
    | nil => simp [want,b,u,h.slot]
    | cons v w => simp [want,b,u,h.slot]

theorem Live.atEnd (h : Live O n s c) (g : halted c) :
    ∃ t e, Command (data p).length (device p) s t ∧
      Read (data p).length t.front t.carry e ∧ e.bit=none ∧
      ray e.port=ray t.marker.port ∧ t.marker=s.marker := by
  have a := h.front
  have m := h.edge.position
  rw [g] at a m
  obtain ⟨e,r,u,_,_,f⟩ := a.drain
  obtain ⟨v,i,j,_,_,z,_⟩ := f.stop
  refine ⟨⟨e.out (data p).length,e.clock,s.marker,(s.slot+1)%p.size⟩,v,
    ⟨e,false,r,u,?_,rfl,rfl⟩,i,j,?_,rfl⟩
  · rw [h.slot,h.label,ForwardTandem.instruction]
    exact .done
  dsimp only
  rw [z.position,m,show level n []=3*n by simp [level,Queue.limit]]

theorem Live.beforeEnd (h : Live O n s c) (g : halted c) (k : Kind) :
    ¬Event (data p).length k s := by
  obtain ⟨e,r,u,l⟩ := h.sense
  rw [g] at u
  have a : ray e.port≠ray s.marker.port := by omega
  rw [Events r]
  cases k <;> simp [u,a]

end Rule30.ForwardRhythm
