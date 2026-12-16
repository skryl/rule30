import Rule30.QueueVetoDualClock

/-! All actual tag commands and their unique durations. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

variable (w : Word) (b : Bool)

theorem priced (i : Nat) (h : Valid w b i) :
    let s := current w b i
    s.phase=Queue.phase program (3*i) ∧
    (clock w b).E+instant w b i=age i s.tape ∧
    s.tape.length≤Queue.Binary.capacity (clock w b) 3 i := by
  obtain ⟨a,e,l⟩ := Uniform.priced w b i h
  refine ⟨a,?_,?_⟩
  · exact e
  rw [Queue.Binary.capacity,show (clock w b).E=(Uniform.clock w b).E from rfl]
  exact l

theorem commandAt (i : Nat) (h : Valid w b i) :
    let c := clock w b
    let t := instant w b i
    let s := current w b i
    State c s t ∧ (∀ j v, parse c 3 (c.row t) j v=true ↔ i=j ∧ v=s.tape) := by
  obtain ⟨a,d,l⟩ := priced w b i h
  exact ⟨⟨_,a,d,by rw [show (Queue.Fast.raw program).length=3 by decide];exact l⟩,
    Queue.Binary.parsed _ d l⟩

theorem uniqueMove (i : Nat) (h : Valid w b (i+1)) :
    let c := clock w b
    let t := instant w b i
    ∃ j, 0<j ∧ (∀ d, Move c [2,1] (c.row t) d ↔ d=j) ∧
      t+j=instant w b (i+1) ∧ State c (CTS.next (current w b i)) (t+j) := by
  have m := lives w b _ h
  have v : Valid w b i := by
    rcases h with q|q
    · exact Or.inl q
    exact Or.inr (by omega)
  obtain ⟨j,q,p,d,_⟩ := Uniform.uniqueMove w b i h
  refine ⟨j,q,?_,d,?_⟩
  · obtain ⟨_,f,g⟩ := priced w b i v
    have u : (current w b i).tape≠[] := m i (by omega)
    obtain ⟨a,r,e⟩ := List.exists_cons_of_ne_nil u
    obtain ⟨_,f',g'⟩ := Uniform.priced w b i v
    rw [e] at f g f' g'
    have a₁ := Queue.Binary.rawMove _ (table w b) f g
    have a₂ := Queue.Binary.rawMove _ (Uniform.table w b) f' g'
    exact fun x => (a₁ x).trans (((a₂ x).symm).trans (p x))
  rw [d]
  have s := (commandAt w b _ h).1
  rwa [current,successor] at s

theorem empties (a : bit w b=false) :
    let n := w.length
    let c := clock w b
    let t := signalAt n
    let e := emptyAt n
    parse c 3 (c.row t) (command n) [false]=true ∧
    (∀ j, Move c [2,1] (c.row t) j ↔ j=e-t) ∧
    parse c 3 (c.row e) (command n+1) []=true := by
  obtain ⟨j,_,m,d,_⟩ := uniqueMove w b (command w.length) (Or.inr (Nat.le_refl _))
  have p := ((commandAt w b (command w.length) (Or.inr (by omega))).2 _ _).mpr ⟨rfl,rfl⟩
  have q := ((commandAt w b (command w.length+1) (Or.inr (Nat.le_refl _))).2 _ _).mpr ⟨rfl,rfl⟩
  have l := (Uniform.Decoy.trueSlot w b).mpr a
  have f := Uniform.Decoy.trueEmpty w b a
  rw [l,f] at d
  rw [l,completed,a] at p
  rw [l] at m
  rw [f,show (current w b (command w.length+1)).tape=[] from drain w b a] at q
  rw [show j=emptyAt w.length-signalAt w.length by omega] at m
  exact ⟨p,m,q⟩

end Rule30.QueueVeto.Frontier.Dual
