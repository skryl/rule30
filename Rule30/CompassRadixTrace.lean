import Rule30.CompassRadixSignal

/-!
A finite observer at trial time t. A promotion gives the child
the available time minus the round trip. The same moving scan and
the same one-cell test are restarted. No list of addresses, number
of stages, or rank is supplied.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open Gray (index)
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)


def trace (w : Nat) (x : Row) (t : Nat) : Option (List Nat) :=
  if q.seen x t then
    let j := q.lookup (q.scan x t)
    if q.last j≤t then
      if q.go w x j then
        if 2*q.delay j<t then
          (trace w (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
        else none
      else if t=q.last j then some [j] else none
    else none
  else none
termination_by t
decreasing_by
  have p := q.fastBound j
  exact Nat.sub_lt (by omega) (Nat.mul_pos (by decide) (show 0<q.delay j by omega))

def event (w : Nat) (x : Row) (t : Nat) := (q.trace w x t).isSome

theorem observed (w : Nat) {x : Row} {j : Nat} (s : Stops x q.source (q.distance j)) (t : Nat) :
    q.trace w x t=
      if q.go w x j then
        if 2*q.delay j<t then
          (q.trace w (frame x (q.delay j)) (t-2*q.delay j)).map (j :: ·)
        else none
      else if t=q.last j then some [j] else none := by
  have u : q.distance j/2<q.last j := q.ready j
  have k := q.fastBound j
  rw [trace]
  by_cases p : q.distance j/2≤t
  · obtain ⟨_,a,b⟩ := q.afterStop s p
    rw [a,if_pos rfl]
    dsimp only
    rw [b]
    by_cases v : q.last j≤t
    · rw [if_pos v]
    rw [if_neg v,if_neg (by omega : ¬2*q.delay j<t),if_neg (by omega : t≠q.last j)]
    simp
  have f : q.seen x t=false :=
    s.1 _ (Nat.succ_pos _) (by have := q.bounded x t;omega)
  rw [f,if_neg (by decide),if_neg (by omega : ¬2*q.delay j<t),if_neg (by omega : t≠q.last j)]
  simp

theorem exactTrace {w n k : Nat} (h : terminal w n k) (t : Nat) :
    q.trace w (q.row n) t=
      if t=q.span n (write n k) then some (Sweep.zeros n (k+1)) else none := by
  revert t
  refine command (motive:=fun a => ∀ t, q.trace w (q.row a) t=
    if t=q.span a (write a k) then some (Sweep.zeros a (k+1)) else none) ?_ ?_ n h
  · intro m f g t
    rw [q.observed w (q.stop f),q.signal f g,decide_eq_false (by omega),if_neg (by decide),
      q.outside f,Sweep.more,Sweep.empty (Nat.le_of_eq f),g.1.1,if_neg (by decide : ¬false=true)];rfl
  intro m j f p g ih t
  have a := (q.fastBound (index (m+2^j))).1
  have b := q.bound rfl (promote f g p)
  rw [q.observed w (q.stop f),q.signal f g,decide_eq_true p,if_pos rfl,
    q.enter f,q.inside f g p,Sweep.reduced f (by omega : j<k+1)]
  split
  · rw [ih]
    split
    · rw [if_pos (by omega)];rfl
    rw [if_neg (by omega)];rfl
  rw [if_neg (by omega)]

theorem alarm {w n v : Nat} (h : moves w n v) (t : Nat) :
    q.event w (q.row n) t=decide (t=q.span n v) := by
  obtain ⟨k,g,rfl⟩ := h
  rw [event,q.exactTrace g]
  split <;> simp_all

def crosses (w : Nat) (x : Row) (t b : Nat) :=
  (q.trace w x t).map fun l => l.any (fun i => decide (b≤i))

theorem passed {w n k : Nat} (h : terminal w n k) (t b : Nat) :
    q.crosses w (q.row n) t b=
      if t=q.span n (write n k) then some (decide (b≤k)) else none := by
  rw [crosses,q.exactTrace h]
  split
  · change some ((Sweep.zeros n (k+1)).any (fun i => decide (b≤i)))=_
    apply congrArg some
    rw [Bool.eq_iff_iff,List.any_eq_true]
    simp only [Sweep.zeros,List.mem_filter,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨p,_⟩,v⟩;omega
    intro p;exact ⟨k,⟨Nat.lt_succ_self _,h.1.1⟩,p⟩
  rfl

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
