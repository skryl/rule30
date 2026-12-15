import Rule30.CompassBellHalfShift

/-!
Two forward cursors on the Bell diagram. They move together except
for one additional strobe by the second cursor on each selected token.
No temporal positions are tested for equality by the controller.
Only the depth of the best disagreement is carried between tokens.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve.Shift
open HeadPilot (q live)
open Queue.Half (Spot target)

inductive Together : Nat → Nat → Nat → Nat → Prop
  | done {t u} : Together t u t u
  | more {t u v w} : Together (t+1) (u+1) v w → Together t u v w

variable {t u v w m n r : Nat} {i j : Int} {x : Row} {s f : State} {b : Bool}

theorem Together.only (a : Together t u v w) : w+t=v+u := by
  induction a <;> omega

theorem move (g : t≤v) (m : Nat) : Together t (t+m) v (v+m) := by
  induction e : v-t generalizing t with
  | zero => rw [show t=v by omega];exact .done
  | succ d ih =>
    apply Together.more
    rw [show t+m+1=t+1+m by omega]
    exact ih (by omega) (by omega)

/-- The last bit says the most recent disagreement failed to set
a record. The stored position starts immediately above the scan. -/
inductive Signal (x : Row) : Nat → Nat → State → Int → Bool → Prop
  | endOf {t u v w s f i b} : Hop x t s ⟨v,false⟩ f → Together t u v w →
      result f (b=true) → Signal x t u s i b
  | token {t u v w s f i b j} : Hop x t s ⟨v,true⟩ f → Together t u v w →
      First x v (w+1) j →
      Signal x v (w+1) f (min i j) (decide (i≤j)) → Signal x t u s i b

def observed (x : Row) : Prop := Signal x 0 0 start q.source false

theorem done (a : Hop x t s ⟨v,false⟩ f) :
    Signal x t (t+m) s i b ↔ result f (b=true) := by
  constructor
  · intro z
    cases z with
    | endOf g _ h =>
      have e := (g.unique a).2
      rwa [e] at h
    | token g _ _ _ => exact nomatch (g.unique a).1
  exact fun z => .endOf a (move (Nat.le_of_lt a.forward) m) z

theorem follow (a : Hop (live r) t s ⟨v,true⟩ f) :
    Signal (live r) t (t+m) s i b ↔
      Signal (live r) v (v+(m+1)) f (min i (index (m+1))) (decide (i≤index (m+1))) := by
  have d := here r v (Nat.succ_pos m)
  constructor
  · intro z
    cases z with
    | endOf g _ _ => exact nomatch (g.unique a).1
    | @token _ _ y w _ k _ _ j g c h u =>
      obtain ⟨e,rfl⟩ := g.unique a
      have p : y=v := congrArg Spot.time e
      subst y
      have eq : w=v+m := by have := c.only;omega
      subst w
      rw [h.unique d] at u
      exact u
  exact fun z => .token a (move (Nat.le_of_lt a.forward) m) d z

def rest (a : Trail x t s (n+1) f) :
    Trail x (a.point 0).time (a.state 0) n f where
  point i := a.point (i+1)
  state i := a.state (i+1)
  begin := a.hop 0 (by omega)
  hop i h := a.hop _ (by omega)
  light i h := (a.light _ (by omega)).trans (by omega)
  final := a.final

theorem signal (a : Trail (live r) t s n f) (h : Best m i) (flag : b=true ↔ interior m) :
    Signal (live r) t (t+m) s i b ↔ result f (interior (m+n)) := by
  induction n generalizing t s m i b with
  | zero =>
    have dark : (a.point 0).lit=false := by
      exact Bool.eq_false_iff.mpr (fun g => Nat.lt_irrefl _ ((a.light 0 (by omega)).mp g))
    have z : Hop (live r) t s ⟨(a.point 0).time,false⟩ f := by
      have start := a.begin
      rw [a.final] at start
      rw [←dark]
      exact start
    rw [done z,propext flag,Nat.add_zero]
  | succ n ih =>
    have lit := (a.light 0 (by omega)).mpr (by omega)
    have z : Hop (live r) t s ⟨(a.point 0).time,true⟩ (a.state 0) := by
      rw [←lit];exact a.begin
    have ok : decide (i≤index (m+1))=true ↔ interior (m+1) := by
      rw [decide_eq_true_eq,interior,←h.record]
      omega
    rw [follow z,ih (rest a) h.more ok,show m+1+n=m+(n+1) by omega]

theorem anyPayload (z : Nat) (w : Bits) :
    observed ((code target z).row w) ↔
      Halts CTS.next target.marked (CTS.initial target.prog w) := by
  obtain ⟨a⟩ := board (Crest.stream target z w) start rfl
  rw [encoded,row] at a ⊢
  have e := signal a empty (b:=false) (by simp [interior])
  simp only [Nat.zero_add] at e
  exact e.trans (allInputs w).symm

theorem correct (w : Bits) :
    observed (input target w) ↔ Halts CTS.next target.marked (CTS.initial target.prog w) :=
  anyPayload (program target) w

theorem equivalent (w : Bits) :
    observed (input target w) ↔ alarm (input target w) :=
  (correct w).trans (detects w).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve.Shift
