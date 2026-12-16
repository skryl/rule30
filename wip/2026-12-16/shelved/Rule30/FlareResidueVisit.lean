import Rule30.FlareResidueTaps

namespace Rule30.TagResidue

/-! The external scheduler has a tick, a read index and a write
index. Its rule reads no suffix or future tag configuration. -/
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Bobbin (bitLift)
variable {p : CTS.Program} {s y : State p} {q r : Fin p.size} {xs ys : Tape p}
variable {i j k t n : Nat}
variable {c : Clock} {a b m d : Nat}

structure Place where
  tick : Nat
  seen : Nat
  written : Nat
deriving Repr, DecidableEq

def start (count : Nat) : Place := ⟨0,0,count⟩
def step (u : Place) (q r : Fin p.size) : Place :=
  ⟨u.tick + delay q r (decide (u.written=u.seen+1)) u.seen u.written,
    u.seen+1,u.written+(push q r).ones.length⟩

def Ready (c : Clock) (u : Place) (s : State p) :=
  c.E+u.tick=age u.seen s ∧ u.written=u.seen+s.ones.length

def Move (c : Clock) (p : CTS.Program) (u v : Place) :=
  ∃ q r : Fin p.size,
    readAt c (c.row u.tick) p u.seen=lookup c u.seen ⟨q,some r⟩ ∧ v=step (p:=p) u q r

inductive Visit (c : Clock) (p : CTS.Program) (count : Nat) : Place → Prop where
  | initial : Visit c p count (start count)
  | next {u v} : Visit c p count u → Move c p u v → Visit c p count v

def Report (c : Clock) (p : CTS.Program) (count : Nat) :=
  ∃ u, Visit c p count u ∧ quiet c p u.seen (c.row u.tick)

variable {u v : Place}

theorem positiveMove (h : Move c p u v) : u.tick<v.tick := by
  obtain ⟨q,r,_,rfl⟩ := h
  exact Nat.lt_add_of_pos_right (later ..)

theorem loaded (e : c.E=age 0 s) : Ready c (start s.ones.length) s :=
  ⟨e,(Nat.zero_add _).symm⟩


theorem nextStep (h : Ready c u (⟨q,r::xs⟩ : State p)) :
    Move c p u (step u q r) ∧ Ready c (step u q r) (pop (⟨q,r::xs⟩ : State p)) := by
  refine ⟨⟨q,r,(read h.1 _).mpr rfl,rfl⟩,?_⟩
  have e : u.written=u.seen+xs.length+1 := by rw [h.2];simp [Nat.add_assoc]
  have l : decide (u.written=u.seen+1)=xs.isEmpty := by
    cases xs with
    | nil => simp [e]
    | cons z zs => simp [e,Nat.add_assoc]
  constructor
  · simp only [step]
    rw [l,e,←Nat.add_assoc,h.1,addDelay]
  simp only [step,pop,List.length_append];omega

theorem uniqueStep (h : Ready c u s) (a : Move c p u v) :
    s.ones≠[] ∧ Ready c v (pop s) ∧ v.seen=u.seen+1 := by
  obtain ⟨q,r,g,rfl⟩ := a
  have f := (read h.1 _).mp g
  rcases s with ⟨b,_|⟨d,xs⟩⟩
  · simp [head] at f
  change (⟨b,some d⟩ : Header p)=⟨q,some r⟩ at f
  cases f
  exact ⟨by simp,(nextStep h).2,rfl⟩


theorem sound (e : c.E=age 0 s) (h : Visit c p s.ones.length u) :
    Ready c u (after s u.seen) := by
  induction h with
  | initial => exact loaded e
  | next _ m ih =>
    obtain ⟨_,b,d⟩ := uniqueStep ih m
    rw [d,after];exact b

theorem complete (h : Ready c u y) (g : Visit c p s.ones.length u)
    (d : (after y k).ones=[]) : Report c p s.ones.length := by
  induction k generalizing y u with
  | zero => exact ⟨u,g,(empty h.1).mpr d⟩
  | succ k ih =>
    rcases y with ⟨q,_|⟨r,xs⟩⟩
    · exact ⟨u,g,(empty h.1).mpr rfl⟩
    rw [afterStart] at d
    obtain ⟨mv,b⟩ := nextStep h
    exact ih b (g.next mv) d

theorem certified (e : c.E=age 0 s) : Report c p s.ones.length ↔ drains s := by
  constructor
  · rintro ⟨u,h,z⟩
    exact ⟨_,(empty (sound e h).1).mp z⟩
  rintro ⟨k,d⟩
  exact complete (loaded e) .initial d


end Rule30.TagResidue
