import Rule30.CompassBellCrestTempoFieldCarryPhaseRaw

/-! No occupied command between the first completed pass and the
probe is omitted. Every one has a locally readable moving phase
and head, and a single bit of the reading changes the eventual
stationary report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

theorem fromTape (p : Nat) (w : Word) (i : Nat) (h : i<w.length) :
    (go (cfg p w) i).tape.head?=w[i]? := by
  induction i generalizing p w with
  | zero => cases w <;> rfl
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons] at h
      rw [go,iterateSource,pop,←go,ih _ _ (by rw [List.length_append];omega),
        List.getElem?_append_left (by omega),List.getElem?_cons_succ]

theorem occupiedChunk (w : Word) (i : Nat) (h : (chunks w)[i]?=some true) :
    ∃u v,w=u++true::v ∧ i=(chunks u).length := by
  induction w generalizing i with
  | nil => simp [chunks] at h
  | cons b w ih =>
    rw [chunks] at h
    by_cases h1 : i<(piece b).length
    · rw [List.getElem?_append_left h1] at h
      have f : b=true ∧ i=0 := by
        cases b <;> simp [piece] at h1
        · match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases h
          | i+8 => omega
        match i with
        | 0 => exact ⟨rfl,rfl⟩
        | 1 | 2 | 3 => cases h
        | i+4 => omega
      obtain ⟨rfl,rfl⟩ := f
      exact ⟨[],w,rfl,rfl⟩
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨u,v,rfl,z⟩ := ih _ h
    refine ⟨b::u,v,rfl,?_⟩
    rw [chunks,List.length_append]
    omega

theorem occupied (w : Word) (i : Nat) (l : firstPass w≤i) (r : i≤probe w)
    (h : (go (start w) i).tape.head?=some true) :
    i=probe w ∨ ∃u v,w=u++true::v ∧ i=command w u := by
  unfold probe command at r
  have z : i-firstPass w<(generated w).length := by
    rw [generated,List.length_append,show (S++H).length=16 by rfl]
    omega
  rw [show i=firstPass w+(i-firstPass w) by omega,plus,(written w).1,fromTape _ _ _ z,
    generated] at h
  by_cases k : i-firstPass w<(chunks w).length
  · rw [List.getElem?_append_left k] at h
    obtain ⟨u,v,g,t⟩ := occupiedChunk w _ h
    exact Or.inr ⟨u,v,g,by unfold command;omega⟩
  rw [List.getElem?_append_right (by omega)] at h
  have e : i-firstPass w-(chunks w).length=3 := by
    have h3 : i-firstPass w-(chunks w).length≤3 := by omega
    generalize i-firstPass w-(chunks w).length=j at h h3 ⊢
    match j with
    | 0 | 1 | 2 => cases h
    | j+3 => omega
  left
  unfold probe command
  omega

theorem every (w : Word) (i : Nat) (l : firstPass w≤i) (r : i≤probe w)
    (h : (go (start w) i).tape.head?=some true) :
    ∃u, read (scene w i) (spot w u)=head (go (start w) i) ∧
      ∀e,FieldBeat.clock (logAt (seed w) (stamp w i) (spot w u) e)
        (deadline w) (parity w^^e) := by
  rcases occupied w i l r h with z | ⟨u,v,rfl,z⟩
  · rw [z]; exact ⟨w,(lastRead w).1,probeClock w⟩
  rw [z];exact ⟨u,(dataRead u v true).1,dataClock u v true⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
