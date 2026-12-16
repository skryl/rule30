import Rule30.TrackQuorumPursuitPairs
import Rule30.TrackQuorumPursuitSweep

/-! Short words on periodically moving probes. We only use the
first two or three sites of each trial. No speed condition, site
constraint between trials or knowledge of the input is required. -/
namespace Rule30.TrackQuorum.Pursuit
open Header (reference)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Band (x : Row) := ∀t : Nat,t<2200 → ∀i : Int,-4≤i → i≤4 →
  run x t i=run reference (t+1) (i+1)

theorem band (P w : Word) (l : 2205≤Header.width P) :
    Band ((Queue.code (Track.Shape.table P)).row w) := by
  intro t h i a b
  exact Header.common P w t i (by omega) (by omega)

theorem twinWidth : 2205≤Header.width Track.Twin.Fixed.P := by
  have a := (Header.lower Track.Twin.Fixed.P).2
  have b := Track.Alphabet.capacity_pos (Track.Twin.symbols Universal.size)
    (Track.Twin.controller Universal.program)
  rw [Track.Twin.Fixed.P,Track.Twin.payload,Track.Alphabet.program_length,
    Track.Alphabet.size,Track.Twin.Fixed.base] at a
  rw [Track.Twin.Fixed.P,Track.Twin.payload]
  omega

theorem universalBand {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Band (Track.Fixed.encoding.row (Track.Fixed.input p s)) ∧ Band (Track.Twin.Fixed.row p s) :=
  ⟨band Track.Fixed.P _ (Nat.le_trans (by decide) Header.fixedSize),
    band Track.Twin.Fixed.P _ twinWidth⟩

variable {x : Row} {s : Nat → Int} {m : Nat}

/-- Each of the four possible pairs occurs, even allowing a
different fixed site for each of the first two positions. -/
theorem double (b : Band x) (e : Periodic s 64 m) (l : m≤32)
    (a : -4≤s 64 ∧ s 64≤4) (d : -4≤s 65 ∧ s 65≤4) (u v : Bool) :
    ∃t : Nat,64≤t ∧ t<2198 ∧ run x t (s t)=u ∧ run x (t+1) (s (t+1))=v := by
  have h := List.all_eq_true.mp Record.checkedTwo (m-1)
    (List.mem_range.mpr (by have := e.1;omega))
  rw [Nat.sub_add_cancel e.1] at h
  obtain ⟨k,z,g,q⟩ := Record.two h (by decide) a d u v
  have t₀ := cycle e (Nat.le_refl _) k
  have t₁ : s (64+m*k+1)=s 65 := by rw [Nat.add_right_comm];exact cycle e (by decide) k
  refine ⟨_,by omega,z,?_,?_⟩
  · rw [t₀,b _ (by omega) _ a.1 a.2];exact g
  rw [t₁,b _ (by omega) _ d.1 d.2];exact q

/-- Each of the eight triples occurs by tick 2199 on every
such trajectory, on every input to either universal compiler. -/
theorem triple (b : Band x) (e : Periodic s 64 m) (l : m≤16)
    (a : -2≤s 64 ∧ s 64≤2) (d : -2≤s 65 ∧ s 65≤2) (f : -2≤s 66 ∧ s 66≤2)
    (u v w : Bool) :
    ∃t : Nat,64≤t ∧ t<2198 ∧ run x t (s t)=u ∧ run x (t+1) (s (t+1))=v ∧
      run x (t+2) (s (t+2))=w := by
  have h := List.all_eq_true.mp Record.checked (m-1)
    (List.mem_range.mpr (by have := e.1;omega))
  rw [Nat.sub_add_cancel e.1] at h
  obtain ⟨k,z,g,q,r⟩ := Record.three h (by decide) a d f u v w
  have t₀ := cycle e (Nat.le_refl _) k
  have t₁ : s (64+m*k+1)=s 65 := by rw [Nat.add_right_comm];exact cycle e (by decide) k
  have t₂ : s (64+m*k+2)=s 66 := by rw [Nat.add_right_comm];exact cycle e (by decide) k
  refine ⟨_,by omega,z,?_,?_,?_⟩
  · rw [t₀,b _ (by omega) _ (by omega) (by omega)];exact g
  · rw [t₁,b _ (by omega) _ (by omega) (by omega)];exact q
  rw [t₂,b _ (by omega) _ (by omega) (by omega)];exact r

end Rule30.TrackQuorum.Pursuit
