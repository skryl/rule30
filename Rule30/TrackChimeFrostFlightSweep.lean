import Rule30.TrackChimeFrostFlightTime

/-! Start at the original high, with no compulsory opening hops.
Inspect the eastern then western bit of each westbound pair.
Every survived bit restores exactly one more initial ray. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def flightTo (x : Row) (n s : Nat) :=
  travels x n (s/2) ∧ (s%2=1 → right x n (s/2+1)=true)

def here (x : Row) (n s : Nat) :=
  if s%2=0 then right x n (s/2+1) else left x n (s/2+1)

def breaks (x : Row) (n s : Nat) := flightTo x n s ∧ here x n s=false

def firstPass (x : Row) (n s m : Nat) :=
  breaks x n s ∧ n<m ∧ flightTo x m (s+1) ∧ ∀u,n<u → u<m → ¬flightTo x u s

theorem sweep (x : Row) (n s : Nat) :
    flightTo x n (s+1) ↔ flightTo x n s ∧ here x n s=true := by
  by_cases z : s%2=0
  · simp [flightTo,here,show (s+1)/2=s/2 by omega,show (s+1)%2=1 by omega,z,
      Nat.zero_ne_one,if_true]
  simp [flightTo,here,show (s+1)/2=s/2+1 by omega,show (s+1)%2=0 by omega,
    show s%2=1 by omega,Nat.zero_ne_one,if_neg z]
  constructor
  · intro h
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp (h _ (by omega) (Nat.le_refl _))
    exact ⟨⟨fun i l u => h _ l (by omega),b⟩,a⟩
  rintro ⟨⟨a,b⟩,c⟩ i l u
  by_cases y : i=s/2+1
  · rw [y,pair,b,c];rfl
  exact a _ l (by omega)

theorem attempt {x : Row} (g : Center.Edge x 15) {n s : Nat} (a : restored x n 15)
    (e : flightTo x n s) (z : restored x n (15-↑s)) :
    here x n s=(!Ruler.frame x n (14-↑s)) := by
  have h : Pulse.Signal x n (14-↑s) (Ruler.frame x n (14-↑s)) :=
    ⟨by rw [g.2 _ (by omega),Bool.false_xor],fun i l => z i (by omega)⟩
  have u := Pulse.edge h (s/2)
  rw [(g.after (s/2)).2 _ (by omega),Bool.false_xor] at u
  have f := transport _ _ _ (valid g a _ e.1)
  rw [here,←u]
  split
  · rw [f.2,show Pulse.column n (14-↑s) (s/2)=west n (s/2)-1 by
      unfold Pulse.column west;omega]
  rw [f.1,show Pulse.column n (14-↑s) (s/2)=west n (s/2)-2 by
    unfold Pulse.column west;omega]

theorem restoredBy {x : Row} (g : Center.Edge x 15) {n : Nat} (a : restored x n 15)
    (s : Nat) : flightTo x n s ↔ restored x n (15-↑s) := by
  induction s with
  | zero =>
    exact ⟨fun _ => by simpa using a,fun _ => ⟨fun u l h => by omega,fun h => by omega⟩⟩
  | succ s ih =>
    rw [sweep]
    constructor
    · rintro ⟨b,c⟩
      have z := ih.mp b
      rw [attempt g a b z,Bool.not_eq_true'] at c
      intro i l
      by_cases e : i=14-↑s
      · rw [e,c,g.2 _ (by omega)]
      exact z _ (by omega)
    intro h
    have z : restored x n (15-↑s) := fun i l => h i (by omega)
    refine ⟨ih.mpr z,?_⟩
    rw [attempt g a (ih.mpr z) z,h _ (by omega),g.2 _ (by omega)];rfl

theorem moveFlight (x : Row) (d n s : Nat) :
    flightTo (Ruler.frame x d) n s ↔ flightTo x (d+n) s := by
  simp only [flightTo,travels,pair,shiftLeft,shiftRight]

theorem moveBreak (x : Row) (d n s : Nat) :
    breaks (Ruler.frame x d) n s ↔ breaks x (d+n) s := by
  simp only [breaks,moveFlight,here,shiftLeft,shiftRight]

theorem movePass (x : Row) (d n s m : Nat) :
    firstPass (Ruler.frame x d) n s m ↔ firstPass x (d+n) s (d+m) := by
  simp only [firstPass,moveBreak,moveFlight,Nat.add_lt_add_iff_left]
  constructor
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,b,c,fun u l h => ?_⟩
    rw [show u=d+(u-d) by omega]
    exact e (u-d) (by omega) (by omega)
  rintro ⟨a,b,c,e⟩
  exact ⟨a,b,c,fun u l h => e (d+u) (by omega) (by omega)⟩

end Rule30.TrackChime.Frost.Flight
