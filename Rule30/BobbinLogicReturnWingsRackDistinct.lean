import Rule30.BobbinLogicReturnWingsRackOrbit

/-! The same finite list of gap words cannot supply arbitrarily wide
rows for these equations. Even on the all-false future, each distance
from the next promoted register needs a different word. This concerns
the Rack phase paths and the exact gap equations, not other encodings. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Drift (Sends)
open Action (act below)
set_option Elab.async false

def preceding (front : Bool) (i : Nat) := if i=0 then front else false

theorem lookup {n : Nat} {front : Bool} {f : Bool → Code} {a : Bool → Data} {g : Code}
    (h : Fits (afterGap front f) (fun b => next (f b)) a g n)
    (b : Bool) {i : Nat} (q : i<n) :
    Sends (port 0 false b ++ [cursor (preceding front i)]) (g i) (lanePath false b)
      ((side (preceding front i) ++ f b i) ++ beginWord false b) := by
  induction i generalizing n g front f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fits] at h
      exact h.1 b
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fits] at h
      have k := ih (front:=false) (f:=fun b => next (f b)) h.2 (by omega)
      rw [show preceding false i=false by simp [preceding]] at k
      exact k

def carried (w : Tape) := below w (port 0 false false)

theorem promoteGap {n : Nat} {f : Bool → Code} {a : Bool → Data} {g : Code}
    (h : Fits initial f a g n) {i : Nat} (q : i+1<n) :
    send (cursor (preceding true i)) (carried (g (i+1)))=
      ⟨1,side (preceding true i) ++ f false i ++ beginWord false false⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fits] at h
    have l := lookup (front:=true) (f:=f) (g:=next g) h.2 false (i:=i) (by omega)
    obtain ⟨u,v⟩ := l
    rw [Action.extend,act,lanePath] at u
    have w := congrArg List.getLast? u
    simp only [act,List.getLast?_concat] at w
    rw [below.append,below] at v
    have s : (send (cursor (preceding true i)) (carried (g (i+1)))).write=1 :=
      Option.some.inj w
    change (send (cursor (preceding true i)) (carried (g (i+1)))).ones=_ at v
    rw [←s,←v]

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}

/-- A fixed word cannot serve two different positions, even on
different dates, at different queue widths and with other codes. -/
theorem distinguish (h : Orbit p R) {t n v m : Nat} {g r : Code}
    (e : R t (n+1) g) (d : R v (m+1) r)
    {i j : Nat} (lt : i<j) (li : i+1<n) (le : j+1<m) :
    carried (g (i+1))≠carried (r (j+1)) := by
  induction i generalizing j n g t m v r with
  | zero =>
    obtain ⟨f,s,_⟩ := h _ _ _ e
    obtain ⟨_,z,_⟩ := h _ _ _ d
    have u := promoteGap s li
    have y := promoteGap z le
    intro w
    have d := congrArg State.write u
    have l := congrArg State.write y
    rw [w,show preceding true 0=true from rfl] at d
    rw [show preceding true j=false by simp [preceding,show j≠0 by omega]] at l
    change (send 0 _).write=1 at d
    change (send 1 _).write=1 at l
    rw [Action.translate,d] at l
    exact (show (1 : Digit)+1≠1 by decide) l
  | succ i ih =>
    obtain ⟨f,s,u⟩ := h _ _ _ e
    obtain ⟨f',z,u'⟩ := h _ _ _ d
    have g1 := promoteGap s li
    have y := promoteGap z le
    intro w
    rw [w,show preceding true (i+1)=false from rfl] at g1
    rw [show preceding true j=false by simp [preceding,show j≠0 by omega],g1] at y
    have same : f false (i+1)=f' false j :=
      List.append_cancel_left (List.append_cancel_right (State.mk.inj y).2)
    have r := u false
    have s' := u' false
    rw [show width n (HiddenTile.Ivy.Fifo.table p t) false=n by simp [width,add]] at r
    rw [show width m (HiddenTile.Ivy.Fifo.table p v) false=m by simp [width,add]] at s'
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        cases m with
        | zero => omega
        | succ m => exact ih r s' (j:=j) (by omega) (by omega) (by omega) (congrArg carried same)

/-- Position 0 is the gap following the old head. The last gap
prints the new tail. Positions 1 through n−1 must differ. -/
theorem separate (h : Orbit p R) {t n : Nat} {g : Code} (e : R t (n+1) g)
    {i j : Nat} (lt : i<j) (le : j+1<n) :
    carried (g (i+1))≠carried (g (j+1)) :=
  distinguish h e e lt (by omega) le

theorem unique (h : Orbit p R) {t n : Nat} {g : Code} (e : R t (n+1) g) :
    ((List.range (n-1)).map fun i => g (i+1)).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.length_map,List.length_range] at hi hj
  simp only [List.getElem_map,List.getElem_range]
  exact fun w => separate h e lt (by omega) (congrArg carried w)

private theorem countCodes (a m : List Tape) (h : a.Nodup) (u : a ⊆ m) :
    a.length ≤ m.length := by
  induction a generalizing m with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    rw [List.nodup_cons] at h
    have g : x ∈ m := u (List.mem_cons_self ..)
    have d := ih (m.erase x) h.2 (by
      intro y w
      have ne : y ≠ x := fun e => h.1 (e ▸ w)
      exact (List.mem_erase_of_ne ne).mpr (u (List.mem_cons_of_mem _ w)))
    rw [List.length_erase_of_mem g] at d
    have p := List.length_pos_of_mem g
    rw [List.length_cons]
    omega

theorem library (h : Orbit p R) {t n : Nat} {g : Code} (e : R t (n+1) g)
    (m : List Tape) (u : ∀i,i+1<n → g (i+1) ∈ m) : n+1 ≤ m.length+2 := by
  have l := countCodes _ m (unique h e) (by
    intro w v
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp v
    exact u i (by have := List.mem_range.mp a;omega))
  rw [List.length_map,List.length_range] at l
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
