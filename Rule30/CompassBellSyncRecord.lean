import Rule30.CompassBellSyncDepth

/-!
A strict blank record with no historical row access. Reset the record
head to the local marker and measure the present row. From then on,
take one step of 32 ordinary diagonal ticks at a time and run the
same horizontal probe. Stop on its first positive flag.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open HeadPilot (q live)
open Ring.Peak (level gap)
open Queue.Half (links)

inductive Seek (x : Row) : Int → Nat → Nat → Prop
  | hit {t d e} : measure (q.after x t) d e true → Seek x d t t
  | more {t u d e} : measure (q.after x t) d e false → Seek x e (t+1) u → Seek x d t u

def hop (x : Row) (t u : Nat) :=
  ∃ d, measure (q.after x t) 6 d true ∧ Seek x d (t+1) u

def roll (x : Row) (n t : Nat) := links (hop x) n 0 t

variable {x : Row} {s t u v w : Nat} {d e : Int} {b : Bool}

theorem flag (a : 0<s) :
    measure (q.after (live s) t) (depth u) e b ↔
      e=max (depth u) (depth (s+t)) ∧ (b=true ↔ level u<level (s+t)) := by
  rw [Ring.advance,measured (by omega) (Int.le_of_lt (deep _)),
    Bool.eq_iff_iff (a:=b),decide_eq_true_eq,compare]

theorem seek (a : 0<s) (h : 0<u) :
    Seek (live s) (depth u) t v ↔
      Heads.Walk (Heads.beat (live u)) (live s) t v := by
  have probe (j : Nat) (b : Bool) :
      Heads.beat (live u) (q.after (live s) j) b ↔ (b=true ↔ level u<level (s+j)) := by
    rw [Ring.advance,Heads.beaten h (by omega)]
  constructor
  · intro g
    generalize e : depth u=d at g
    induction g with
    | hit f =>
      rw [←e] at f
      exact .stop ((probe ..).mpr (((flag a).mp f).2))
    | @more i _ _ y f _ ih =>
      rw [←e] at f
      obtain ⟨rfl,z⟩ := (flag a).mp f
      refine .step ((probe ..).mpr z) (ih ?_)
      exact (Int.max_eq_left (Int.le_of_not_gt (fun q =>
        Bool.false_ne_true (z.mpr ((compare ..).mp q))))).symm
  intro g
  induction g with
  | stop f => exact .hit ((flag a).mpr ⟨rfl,(probe ..).mp f⟩)
  | @step i _ f _ ih =>
    have z := (probe ..).mp f
    refine .more ((flag a).mpr ⟨rfl,z⟩) ?_
    have r : depth (s+i)≤depth u := Int.le_of_not_gt (fun q =>
      Bool.false_ne_true (z.mpr ((compare ..).mp q)))
    rw [Int.max_eq_left r]
    exact ih

theorem advance (a : 0<s) :
    hop (live s) t v ↔ v=t+gap (s+t) := by
  have f (d : Int) : measure (q.after (live s) t) 6 d true ↔ d=depth (s+t) := by
    rw [Ring.advance,measured (by omega) (Int.le_refl _)]
    have z := deep (s+t)
    simp [Int.max_eq_right (Int.le_of_lt z),z]
  simp only [hop,f,exists_eq_left]
  rw [seek a (by omega),←Ring.advance,Heads.firstBeat a]

theorem same (a : 0<s) : hop (live s) t u ↔ Heads.hop (live s) t u := by
  simp only [advance a,Heads.hop,Heads.chase a,exists_and_left,exists_eq,and_true]

theorem link (a : 0<s) (g : Ring.Peak.crest (live s) t) :
    hop (live s) t u ↔ Ring.Peak.Link (live s) t u :=
  (same a).trans (Heads.link a g)

theorem elapsed (a : 0<s) (n t : Nat) :
    roll (live s) n t ↔ s+t=Queue.Half.clock s n := by
  have eq : hop (live s)=Heads.hop (live s) := by
    funext i j;exact propext (same a)
  rw [roll,eq,Heads.count a n (fun _ h => absurd h (Nat.not_lt_zero _))]
  exact Duet.span a n t

inductive Read (x : Row) : Nat → Nat → Prop
  | hit {t u} : hop x t u → Crest.unitJump (Ring.Peak.jump x t u) → Read x t u
  | more {t u v} : hop x t u → ¬Crest.unitJump (Ring.Peak.jump x t u) →
      Read x u v → Read x t v

theorem forward (a : 0<s) (g : Read (live s) t u) : t<u := by
  induction g with
  | hit f _ =>
    rw [(advance a).mp f]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  | more f _ _ ih =>
    rw [(advance a).mp f] at ih
    omega

theorem unique (a : 0<s) (g : Read (live s) t u) (h : Read (live s) t v) : u=v := by
  have eq {i j k} (b : hop (live s) i j) (c : hop (live s) i k) :
      j=k := ((advance a).mp b).trans ((advance a).mp c).symm
  induction g with
  | hit f z =>
    cases h with
    | hit k _ => exact eq f k
    | more k _ _ => cases eq f k;contradiction
  | more f z _ ih =>
    cases h with
    | hit k _ => cases eq f k;contradiction
    | more k _ l => cases eq f k;exact ih l

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
