import Rule30.TrackLyricJitter

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

def wire (P : CTS.Program) (u : Word) (η : Lane) (Y : Dates) (r : Nat) :=
  let i := r-offset P u
  if offset P u≤r then (η i).map (fun d => optional (Y i)+d) else none

def route (P : CTS.Program) (u : Word) (η : Lane) := wire P u η (Z P u)

variable {P : CTS.Program} {u : Word} {η : Lane} {k d r t : Nat}
    (q : Ongoing P u) (w : Drop P u η)

theorem inserted (Y : Dates) :
    wire P u η Y r=some t ↔ ∃k d,r=slot P u k ∧ η k=some d ∧ t=optional (Y k)+d := by
  constructor
  · intro a
    unfold wire at a
    dsimp only at a
    split at a
    · rename_i e
      cases f : η (r-offset P u) with
      | none => rw [f] at a;contradiction
      | some d =>
        rw [f,Option.map,Option.some.injEq] at a
        exact ⟨_,_,by unfold slot;omega,f,a.symm⟩
    contradiction
  rintro ⟨k,d,rfl,h,rfl⟩
  simp only [wire,slot,Nat.add_sub_cancel_left,h,Option.map,
    if_pos (Nat.le_add_right (offset P u) k)]

include q w in
theorem proper : Proper (route P u η) := by
  intro r t b
  obtain ⟨k,d,e,y,a⟩ := (inserted _).mp b
  rw [a,e]
  exact timed q w y

include w in
theorem eligible (r : Nat) :
    Early (route P u η) r ↔
      ∃k d,r=slot P u k ∧ η k=some d ∧ (line P u k).length≤10 := by
  constructor
  · rintro ⟨c,v,f⟩
    obtain ⟨k,d,rfl,a,rfl⟩ := (inserted _).mp v
    exact ⟨_,_,rfl,a,(short w a).mp f⟩
  rintro ⟨k,d,rfl,a,b⟩
  exact ⟨_,(inserted _).mpr ⟨_,_,rfl,a,rfl⟩,(short w a).mpr b⟩

/-- No optional event at or beyond the current rank has yet been used. -/
def history (η : Lane) (k i : Nat) := if i<k then η i else none

include q in
theorem causal (Y : Dates) (η : Lane) (f : ∀i,i<k → Y i=Z P u i) :
    Agree (wire P u (history η k) Y) (route P u η)
      (beginAt (Z P u k)+3*blockTime) := by
  intro r c v
  rw [inserted,route,inserted]
  constructor
  · rintro ⟨i,d,e,y,h⟩
    have t : i<k := by
      by_cases a : i<k
      · exact a
      rw [history,if_neg a] at y;contradiction
    rw [history,if_pos t] at y
    rw [f i t] at h
    exact ⟨_,_,e,y,h⟩
  rintro ⟨i,d,e,y,h⟩
  have t : i<k := by
    rcases Nat.lt_trichotomy i k with a|a|a
    · exact a
    · rw [a] at h;unfold optional at h;unfold blockTime at v h;omega
    have b : slot P u k+1≤slot P u i := by unfold slot;omega
    have z := increasing b
    have m := lower q i
    have n := upper q k
    have p := broad (slot P u i)
    unfold optional at h
    unfold blockTime at v h p;omega
  exact ⟨_,_,e,by rw [history,if_pos t,y],by rw [f _ t];exact h⟩

end Rule30.TrackLyric
