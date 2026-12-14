import Rule30.ForwardSliceControl

/-!
The unedited physical launch is preserved by both clock modes.
During the initial scan the reserve stores an unbounded append
offset. It is discarded once the initial end has been observed.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel launch limit phase skip production install)
open Pulse (Word)
open CTS (Program Config initial next)

variable {p : Program} {w : Word} {f : Source} {v : Config p} {c : Control}

theorem Tracks.row (h : Tracks w c v) :
    (panel p).after ((code p).row w) (c.time (limit 0 w))=install p c.head v.tape := by
  rw [ForwardQueue.encoded,Queue.Panel.clock,h.actual]
  rfl

theorem Tracks.advance (h : Tracks w c v) {b : Bool} (g : v.tape.head?=some b)
    (a : c.reserve.isSome → c.head<limit 0 w) :
    Tracks w (c.move (device p) b) (next v) := by
  obtain ⟨s,q,k,r,t⟩ := c.shift (device p) b (limit 0 w)
  rw [room] at k
  rw [instruction] at s
  obtain ⟨i,d⟩ := v
  cases d with
  | nil => contradiction
  | cons bit tail =>
    have l : i=phase p c.head := h.turn
    have y : bit=b := Option.some.inj g
    subst i bit
    have u := h.full
    change limit c.head (b::tail)=c.endAt (limit 0 w) at u
    rw [Queue.consLimit] at u
    let new := production p c.head b
    have m : next (Config.mk (phase p c.head) (b::tail))=
        Config.mk (phase p (c.head+3)) (tail++new) := by
      have rot := Queue.rotation p c.head
      cases b <;> simp [next,new,production] <;> exact Fin.ext rot
    rw [m]
    constructor
    · rw [q]
    · rw [q,k,←u]
      simp [limit,new,Nat.mul_add,Nat.add_assoc]
    · rw [q,s,←u,←Nat.add_assoc,h.actual]
      exact (Queue.crossed p c.head b tail).2
    intro deferred
    rw [r] at deferred
    obtain ⟨prefix_,rest,d,m,e⟩ := h.prior deferred
    change b::tail=prefix_++rest at d
    cases prefix_ with
    | nil =>
      have z := a deferred
      rw [limit,List.length_nil] at m
      omega
    | cons head prefix_ =>
      obtain ⟨rfl,u⟩ := List.cons.inj d
      refine ⟨prefix_,rest++new,?_,?_,?_⟩
      · simp [u]
      · rw [q,←Queue.consLimit _ b]
        exact m
      rw [q,t deferred,←Nat.add_assoc,e,Queue.pop]

theorem Resolved.move {b : Bool} (h : Resolved w v (c,some b)) :
    Tracks w (c.move (device p) b) (next v) :=
  h.tracked.advance h.head.symm h.left

/-- Even when the initial end is still ahead, the two *primary*
samples are the raw bits of the true active launch's pop. -/
theorem Tracks.delayed (h : Tracks w c v) (g : genuine p w f)
    (a : c.head<limit 0 w) (u k : Nat) (e : k≤depth p (c.head+2)) :
    f k ((panel p).P*(c.time (limit 0 w)+u))=f k ((panel p).P*(c.elapsed+u)) := by
  cases z : c.reserve with
  | none => simp [Control.time,z]
  | some q =>
    obtain ⟨v,_,_,m,_⟩ := h.prior (by simp [z])
    have r : c.head+3≤limit 0 w := by unfold limit at m a ⊢;omega
    obtain ⟨d,y⟩ := Nat.pow_dvd_pow 2 r
    rw [Control.time,z]
    dsimp only
    rw [y,Nat.mul_assoc,Nat.add_right_comm _ _ u]
    exact g.deferred _ _ _ _ e

end Rule30.ForwardSlice
