import Rule30.CompassBellSyncLead

/-!
The timer is one moving head and a sign bit. Its units are strobes.
A finite control can run a whole cycle by moving the timer only in
its initial portion. A return to zero is detected on the current
row by the two local reads of the marker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open HeadPilot (q live)

def sweep (down : Bool) (x : Row) (p : Pointer) : Nat → Pointer
  | 0 => p
  | n+1 => change (q.after x (n+1)) down (sweep down x p n)

theorem swept (down : Bool) (s : Nat) (v : Int) (n : Nat) :
    sweep down (live s) (place v) n=place (if down then v-n else v+n) := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,ih,Ring.advance]
    rw [show change (live (s+(n+1))) down (place (if down then v-↑n else v+↑n))=_
      from unitStep _ _ _]
    congr 1
    cases down <;> simp <;> omega

inductive Return : Row → Pointer → Nat → Prop
  | now {x p} : zero x p.ray=true → Return x p 0
  | step {x p t} : zero x p.ray=false →
      Return (q.after x 1) (change (q.after x 1) false p) t → Return x p (t+1)

variable {s u v d m t : Nat} {x : Row} {p r w : Pointer}

theorem returning (s n t : Nat) :
    Return (live s) (place (-(n:Int))) t ↔ t=n := by
  induction n generalizing s t with
  | zero =>
    have g : zero (live s) (place (-(0:Nat):Int)).ray=true := atZero _ _
    constructor
    · intro f
      cases f with
      | now => rfl
      | step h _ => exact False.elim (Bool.false_ne_true (h.symm.trans g))
    rintro rfl;exact .now g
  | succ n ih =>
    let a := place (-(↑(n+1:Nat):Int))
    have g : zero (live s) a.ray=false := by
      unfold a live
      rw [atZero,decide_eq_false (by omega)]
    have e : change (q.after (live s) 1) false a=place (-(n:Int)) := by
      rw [Ring.advance]
      unfold a live
      rw [unitStep]
      congr 1
      simp;omega
    constructor
    · intro f
      cases f with
      | now h => exact False.elim (Bool.false_ne_true (g.symm.trans h))
      | step _ h =>
        rw [e,Ring.advance] at h
        exact congrArg Nat.succ ((ih _ _).mp h)
    rintro rfl
    refine .step g ?_
    rw [e,Ring.advance]
    exact (ih _ _).mpr rfl

def Land (x : Row) (p : Pointer) (y : Row) :=
  ∃ t, Return x p t ∧ y=q.after x t

theorem landed (s n : Nat) (y : Row) :
    Land (live s) (place (-(n:Int))) y ↔ y=live (s+n) := by
  simp only [Land,returning,exists_eq_left,Ring.advance]

/-- Repeat a fixed cycle, stopping at the event of the simultaneous
record detector. The duration is an annotation shared by both heads. -/
inductive Brake (d m : Nat) : Row → Pointer → Nat → Pointer → Prop
  | stop {x p} : Brake d m x p 0 p
  | cycle {x p t r} :
      Brake d m (q.after x d) (sweep true x p m) t r → Brake d m x p (d+t) r

theorem Brake.unique (a : 0<d) (e : Brake d m x p t r) (h : Brake d m x p t w) :
    r=w := by
  induction e with
  | stop =>
    generalize g : 0=t at h
    cases h with
    | stop => rfl
    | cycle => omega
  | @cycle x p t r _ ih =>
    generalize g : d+t=z at h
    cases h with
    | stop => omega
    | cycle q =>
      cases Nat.add_left_cancel g
      exact ih q

theorem Brake.take (d m s : Nat) (v : Int) (n : Nat) :
    Brake d m (live s) (place v) (n*d) (place (v-↑(n*m))) := by
  induction n generalizing s v with
  | zero => simp;exact .stop
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm _ d]
    refine .cycle ?_
    rw [Ring.advance,swept,if_pos rfl,Nat.succ_mul,
      show v-↑(n*m+m)=v-↑m-↑(n*m) by omega]
    exact ih ..

theorem Brake.exact (a : 0<d) (n : Nat) (v : Int) :
    Brake d m (live s) (place v) (n*d) w ↔ w=place (v-↑(n*m)) := by
  exact ⟨fun h => h.unique a (Brake.take ..),by rintro rfl;exact Brake.take ..⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
