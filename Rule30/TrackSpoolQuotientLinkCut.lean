import Rule30.TrackSpoolQuotientLinkExchange

/-!
Any populated pair slot qualifies. These statements need no precomputed
branch or residue assumption. The physical first read supplies the
evidence for both the branch and the position inside its group.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop
open LampStop.Octave (Op Edge execute tape tape_append execute_append flow origin)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

theorem preserved (q : R) (v : List Cell) : right (walk q v)=right q := by
  induction v generalizing q with
  | nil => rfl
  | cons c v ih =>
    rw [walk,ih]
    by_cases h : c.key=.hold
    · rw [Cell.move,if_pos h]
      exact (tick q c.lit).2.2.1
    rw [Cell.move,if_neg h]

def Present (w : Tape) (u v : List Cell) :=
  strip w=u++hit::v ∧ (mask false (board w) w.length)[u.length]?=some true

variable {w : Tape} {u v : List Cell}

theorem Present.active (h : Present w u v) :
    walk (enter w) u=0 ∧ enter w=0 ∧ walk 0 v=0 := by
  obtain ⟨l,g⟩ := h
  rw [physical,l,join,List.getElem?_append_right (by simp [axis_size]),axis_size,
    Nat.sub_self,axis,List.getElem?_cons_zero,Option.some.injEq] at g
  have p : ∀q,hit.hit q=true ↔ q=0 := by decide +kernel
  have a := (p _).mp g
  have y := preserved (enter w) u
  rw [a] at y
  have e : enter w=0 := by
    unfold enter at *
    exact (by decide : ∀i,right 0=right (mode i) → mode i=0) _ y
  have z := closed w
  rw [l,walk_append,a,walk,e] at z
  exact ⟨a,e,z⟩

theorem Present.silent (h : Present w u v) (t : Nat) :
    ¬detector.fires (run (board w) t) := by
  rw [alarm]
  exact fun y => y.2 ((normal w).mp h.active.2.1)

def begin (n i : Nat) := 3552*(8*n+120+244*i+120)
def tickAt (n i : Nat) := begin n i+63
def port (n l : Nat) := origin (duration n) (123+244*l+120+1)
def site (n l : Nat) := port n l-4
def pivot (w : Tape) (i : Nat) := run (board w) (begin w.length i)

theorem Present.installed (h : Present w u v) :
    let x := pivot w u.length
    let j := port w.length v.length
    Edge x j .a 0 ∧ ∀r,r<j → x r=Octave.west (duration w.length) (.s34::rest v) r := by
  obtain ⟨a,d⟩ := Octave.through 0 (front w u) (.s34::rest v)
  have y := split w u v h.1
  rw [←y,date,front_step w u h.active.1,front_size,List.length_cons,rest_size] at a
  rw [←y,date,front_size,List.length_cons,rest_size] at d
  exact ⟨a,d⟩

theorem Present.normal_pair (h : Present w u v) :
    run (board w) (tickAt w.length u.length) (site w.length v.length)=true ∧
    run (board w) (tickAt w.length u.length+7104) (site w.length v.length-2448)=true := by
  obtain ⟨a,d⟩ := h.installed
  unfold Octave.west at d
  rw [List.length_cons,rest_size] at d
  have z := dual (v:=v) a d
  rw [pivot,←run_add,←run_add] at z
  rw [site,show port w.length v.length-4-2448=port w.length v.length-2452 by omega]
  exact z

end Rule30.TrackSpool.Quotient.Link
