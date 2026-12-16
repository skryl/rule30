import Rule30.TrackChimeFrostFlightGaugeSplitQuiet

/-! A fixed predicate drives each count. An active read can
therefore use an all-zero test with no saved clock values. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Next (f : Nat → Prop) (s t : Nat) := s<t ∧ f t ∧ ∀u,s<u → u<t → ¬f u

inductive Hits (f : Nat → Prop) : Nat → Nat → Nat → Prop
  | now {s} : Hits f s 0 s
  | again {s u k t} : Next f s u → Hits f u k t → Hits f s (k+1) t

def Match (x : Row) (e : Int) (q p : List Nat) (s t : Nat) :=
  Quiet x e (older q p) t ∧ Same x e (stored q p) s t

variable {x : Row} {e : Int} {s t : Nat} {q p : List Nat}

theorem split (h : Quiet x e (older q p) s) :
    Match x e q p s t ↔ Same x e p s t := by
  have a : stored q p ++ older q p=p := List.take_append_drop ..
  have m (d : Nat) : d∈p ↔ d∈stored q p ∨ d∈older q p := by
    rw [←List.mem_append,a]
  constructor
  · rintro ⟨u,v⟩ d l
    rcases (m d).mp l with z|z
    · exact v d z
    rw [h _ z,u _ z]
  intro v
  exact ⟨fun d l => (v d ((m _).mpr (.inr l))).trans (h _ l),
    fun d l => v d ((m _).mpr (.inl l))⟩

theorem hits {w : Word} {r : Nat} {f : Nat → Prop}
    (a : ∀t,f t ↔ Same (Ribbon.row w) (Ribbon.edge w) (taps r) s t) (k : Nat) :
    Hits f s k t ↔ t=s+k*2^r := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    constructor
    · intro y;cases y;rfl
    rintro rfl;exact .now
  | succ k ih =>
    have m (u : Nat) : Next f s u ↔ u=s+2^r := by
      rw [←returns w,Next,Return]
      simp only [a]
    have z (u : Nat) (l : u=s+2^r) : Hits f u k t ↔ t=u+k*2^r := by
      have j := ((returns w r s u).mpr l).2.1
      apply ih
      intro y
      rw [a,Same,Same]
      exact forall_congr' fun d => forall_congr' fun l => by rw [j _ l]
    rw [Nat.succ_mul]
    constructor
    · intro h
      cases h with
      | again y c =>
        have g := (m _).mp y
        have := (z _ g).mp c
        omega
    intro y
    exact .again ((m _).mpr rfl) ((z _ rfl).mpr (by omega))

theorem quietHits {w : Word} {r : Nat}
    (h : Quiet (Ribbon.row w) (Ribbon.edge w) (taps r) s) (k : Nat) :
    Hits (Quiet (Ribbon.row w) (Ribbon.edge w) (taps r)) s k t ↔ t=s+k*2^r := by
  apply hits (r:=r)
  intro u
  unfold Quiet Same
  exact forall_congr' fun d => forall_congr' fun l => by rw [h _ l]

end Rule30.TrackChime.Frost.Flight.Gauge.Split
