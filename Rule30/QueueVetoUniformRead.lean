import Rule30.QueueVetoUniformClock

/-! Move uniqueness on the width-dependent clock. The startup cost
is charged only once, before the first source command. -/
namespace Rule30.QueueVeto.Frontier.Uniform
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

variable (w : Word) (b : Bool)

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
  obtain ⟨_,_,j,q,p,d,_⟩ := move fixed w b i m
  have z : instant w b i+j=instant w b (i+1) := by rw [instant,instant,Nat.add_assoc,d]
  refine ⟨j,q,?_,z,?_⟩
  · obtain ⟨_,f,g⟩ := priced w b i v
    have u : (current w b i).tape≠[] := m i (by omega)
    obtain ⟨a,r,e⟩ := List.exists_cons_of_ne_nil u
    obtain ⟨_,f',g'⟩ := Queue.Binary.reaches (c:=sender fixed w b) rfl (lives w b i v)
    change (sender fixed w b).E+time w b i=age i (current w b i).tape at f'
    change (current w b i).tape.length≤Queue.Binary.capacity (sender fixed w b) 3 i at g'
    rw [e] at f g f' g'
    have a₁ := Queue.Binary.rawMove _ (table w b) f g
    have a₂ := Queue.Binary.rawMove _ (Frontier.table fixed w b) f' g'
    exact fun x => (a₁ x).trans (((a₂ x).symm).trans (p x))
  rw [z]
  have s := (commandAt w b _ h).1
  rwa [current,successor] at s

theorem generatedAt :
    let t := instant w b (command w.length)
    let c := clock w b
    epoch w.length+t=(if bit w b then 13 else 7)*power w.length ∧
    parse c 3 (c.row t) (command w.length) (Parity.result (bit w b))=true ∧
    c.row t (c.tap (rank w.length))=bit w b := by
  have v : Valid w b (command w.length) := Or.inr (by omega)
  have z := ((commandAt w b _ v).2 _ _).mpr ⟨rfl,rfl⟩
  rw [completed] at z
  refine ⟨?_,z,?_⟩
  · change epoch w.length+(slot w b+activation w b)=_
    rw [←Nat.add_assoc,(aligned w b).1,alternatives,twice]
    have h := startCost w b
    split <;> omega
  rw [instant,shared,sameTap]
  exact raw fixed w b

end Rule30.QueueVeto.Frontier.Uniform
