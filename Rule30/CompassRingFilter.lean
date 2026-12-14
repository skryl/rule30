import Rule30.CompassRingCoverStop

/-!
An observer may keep one bit of feedback, with arbitrary initialization
and arbitrary transition and emission tables, inspecting one fixed
cell on every tick. An emission is final. The quiet empty orbit
already forces any live state with an emitting edge to have a
permanently safe alternative.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Filter
open Cover (emptyRow hits)
open Pulse (Word)

structure Machine where
  start : Bool
  next : Bool → Bool → Option Bool

def state (m : Machine) (x : Row) (i : Int) : Nat → Option Bool
  | 0 => some m.start
  | t+1 => (state m x i t).bind (fun b => m.next b (run x t i))

def fires (m : Machine) (x : Row) (i : Int) := ∃ t, state m x i t=none

variable {m : Machine} {i : Int} {q a : Bool}

private theorem present (i : Int) (a b : Bool) :
    ∃ t, run emptyRow t i=a ∧ run emptyRow (t+1) i=b ∧ run emptyRow (t+2) i=a := by
  obtain ⟨t,g⟩ := Cover.allFive true i (fun k => if k=1 then b else a)
  exact ⟨t,by simpa [Cover.dt,Cover.dx] using g 0 (by decide),
    by simpa [Cover.dt,Cover.dx] using g 1 (by decide),
    by simpa [Cover.dt,Cover.dx] using g 2 (by decide)⟩

private theorem live (h : ¬fires m emptyRow i) (t : Nat) :
    ∃ b, state m emptyRow i t=some b := by
  cases e : state m emptyRow i t with
  | none => exact False.elim (h ⟨t,e⟩)
  | some b => exact ⟨b,rfl⟩

private theorem forced (h : ¬fires m emptyRow i) (g : m.next q a=none)
    (t : Nat) (e : run emptyRow t i=a) : state m emptyRow i t=some (!q) := by
  obtain ⟨b,f⟩ := live h t
  have d : b≠q := by
    rintro rfl
    apply h
    exact ⟨t+1,by rw [state,f,e,Option.some_bind,g]⟩
  rw [Bool.eq_not_of_ne d] at f
  exact f

theorem safe (h : ¬fires m emptyRow i) (g : m.next q a=none) (b : Bool) :
    m.next (!q) b=some (!q) := by
  obtain ⟨t,p,r,_⟩ := present i a a
  have hold := forced h g (t+1) r
  rw [state,forced h g t p,p,Option.some_bind] at hold
  obtain ⟨u,e,f,z⟩ := present i a b
  have seen := forced h g (u+2) z
  rw [state,state,forced h g u e,e,Option.some_bind,hold,Option.some_bind,f] at seen
  exact seen

theorem edge {x : Row} (g : fires m x i) : ∃ q a, m.next q a=none := by
  obtain ⟨t,e⟩ := g
  induction t with
  | zero => contradiction
  | succ t ih =>
    rw [state] at e
    cases v : state m x i t with
    | none => exact ih v
    | some b =>
      rw [v,Option.some_bind] at e
      exact ⟨b,_,e⟩

private theorem settles (h : ¬fires m emptyRow i) (g : m.next q a=none) (b : Bool) :
    m.next m.start b≠some q := by
  intro same
  by_cases e : m.start=q
  · rw [e] at same
    have d : a≠b := by rintro rfl;rw [g] at same;contradiction
    have stays (t : Nat) : state m emptyRow i t=some q := by
      induction t with
      | zero => rw [state,e]
      | succ t ih =>
        by_cases z : run emptyRow t i=a
        · have u := forced h g t z
          rw [ih,Option.some.injEq] at u
          simp at u
        have v : run emptyRow t i=b := by
          rw [Bool.eq_not_of_ne z,←Bool.eq_not_of_ne (Ne.symm d)]
        rw [state,ih,v,Option.some_bind,same]
    obtain ⟨t,v,_⟩ := present i a a
    have u := forced h g t v
    rw [stays,Option.some.injEq] at u
    simp at u
  rw [Bool.eq_not_of_ne e,safe h g,Option.some.injEq] at same
  simp at same

/-- If the empty input stays silent, a one-bit machine can only
announce on the very first sample. -/
theorem immediate (h : ¬fires m emptyRow i) (x : Row) :
    fires m x i ↔ m.next m.start (x i)=none := by
  constructor
  · intro hit
    obtain ⟨q,a,g⟩ := edge hit
    cases e : m.next m.start (x i) with
    | none => rfl
    | some b =>
      have neq : b≠q := fun d => settles h g (x i) (by rwa [←d])
      rw [Bool.eq_not_of_ne neq] at e
      have stays (n : Nat) : state m x i (n+1)=some (!q) := by
        induction n with
        | zero => rw [state,state,run,Option.some_bind,e]
        | succ n ih => rw [state,ih,Option.some_bind,safe h g]
      obtain ⟨t,f⟩ := hit
      cases t with
      | zero => contradiction
      | succ t => rw [stays] at f;contradiction
  intro e
  exact ⟨1,by rw [state,state,run,Option.some_bind,e]⟩

theorem impossible (m : Machine) (i : Int) :
    ¬(∀ w, hits w ↔ fires m (code.row w) i) := by
  intro g
  have h : ¬fires m emptyRow i := fun e => miss ((g []).mpr e)
  let d := (-i).toNat
  have same := Window.indistinguishable d 0 i (by unfold d;omega)
  rw [Ruler.origin,Ruler.origin] at same
  have alert := (g _).mp ((Window.marked true d).mpr rfl)
  rw [immediate h,same,←immediate h] at alert
  exact Bool.noConfusion ((Window.marked false d).mp ((g _).mpr alert))

end Rule30.Rotor.Front.Pair.Compass.Ring.Filter
