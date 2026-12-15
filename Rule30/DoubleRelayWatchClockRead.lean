import Rule30.DoubleRelayWatchClockSim

/-!
On the live countdown, the PC is one unmodified cell, Y is a distance,
and X is the rephased bank. A single row reader also covers the test,
the halt state and every later visit to the quiet loop.
-/
namespace Rule30.Two.Feedback.Five.Watch.Clock
open Layout

def observe (c : Layout) (x : Row) (m : Nat) : Config PC :=
  let d := c.find x m
  let h := c.center x m d 0
  let u := c.read x m
  if m<d then stage u.x (d-m-1) h
  else if m=d then leave u.x h else u

variable {c : Layout} {x : Row} {z : Config PC}
variable (speed : c.beat=1)
include speed

theorem StateAt.read (w : StateAt c z x) {m : Nat} (u : c.Bounded x m) :
    observe c x m=z := by
  cases w with
  | @scan a y r fit ok =>
    have b := fields a y r speed
    have g : c.find (input c a y r) m=m+(y+1) := by
      apply located
      · rw [show c.station+1+↑m-↑(m+(y+1))=c.station-y by omega,b.2.1]
      · intro j hj
        exact b.2.2.1 _ (by omega)
      rw [duration speed];omega
    have l : c.center (input c a y r) m (m+(y+1)) 0=r := by
      rw [center,show 0+(c.station+↑m-↑(m+(y+1)))=c.station-y-1 by omega,b.1]
    have h : (c.read (input c a y r) m).x=a := by
      rw [form _ _ _ speed,readHere fit ok];rfl
    simp only [observe,g,l,h,if_pos (by omega : m<m+(y+1)),
      show m+(y+1)-m-1=y by omega]
  | @armed a q fit =>
    have e : c.head 0=c.station := by rw [head,Layout.zero,Int.natCast_zero,Int.sub_zero]
    have g : c.find (c.board a q 0) m=m := by
      apply located
      · rw [Int.add_sub_cancel]
        have t := c.top a q 0
        rwa [e] at t
      · intro j hj
        exact c.far a q 0 _ (by unfold head;omega)
      omega
    have l : c.center (c.board a q 0) m m 0=q := by
      rw [center,Int.add_sub_cancel,Int.zero_add]
      have b := c.bit a q 0
      rw [e,Layout.zero] at b
      exact b
    simp only [observe,g,l,readHere fit (Nat.zero_le _),if_neg (by omega : ¬m<m),
      if_true,active]
  | @done a q t fit enough _ =>
    have p : 0<t := by unfold spend at enough;omega
    have h : t≤m := by
      by_cases b : t≤m
      · exact b
      have g := u _ (by omega : c.station+1+m<c.station+1+t)
      rw [last] at g
      contradiction
    have g : c.find (run (c.board a q 0) t) m=m-t := by
      apply located
      · rw [show c.station+1+↑m-↑(m-t)=c.station+1+t by omega,c.last]
      · intro j hj
        rw [later,blankLater _ _ _ _ _ (by omega)]
      omega
    simp only [observe,g,readDone fit p h,if_neg (by omega : ¬m<m-t),
      if_neg (by omega : m≠m-t)]

theorem scanning (a y : Nat) (r : Bool) (fit : a<2^c.width) (ok : y+1≤c.capacity) :
    observe c (input c a y r) 0=stage a y r := by
  apply StateAt.read speed (.scan fit ok)
  intro j hj
  exact (fields a y r speed).2.2.1 _ (by omega)

theorem StateAt.unique {s : Config PC} (h : StateAt c z x) (g : StateAt c s x) : z=s := by
  have e : ∃ m, c.Bounded x m := by
    cases h with
    | @scan a y r _ _ =>
      exact ⟨0,fun j hj => (fields a y r speed).2.2.1 j (by omega)⟩
    | @armed a q _ =>
      exact ⟨0,fun j hj => c.far a q 0 j (by unfold head;omega)⟩
    | @done a q t _ _ _ =>
      refine ⟨t,?_⟩
      intro j hj
      rw [later,blankLater _ _ _ _ _ (by omega)]
  obtain ⟨m,b⟩ := e
  exact (h.read speed b).symm.trans (g.read speed b)

end Rule30.Two.Feedback.Five.Watch.Clock
