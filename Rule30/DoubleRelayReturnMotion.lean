import Rule30.DoubleRelayReturnAlarm

/-!
The western mark stores the sum of the live registers, in units
of 512 sites with a 256-site correction for a half passage. Once X
is exhausted the very same mark conducts the final Y countdown.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler
open Drift (span)

def lag (r q c : Nat) := 64+512*r+256*q+512*c
def Ride (x : Row) (r q c : Nat) :=
  ∃ u, Drift.Flow u r q ∧ Rightmost x u (-(lag r q c:Int))

def gap (p : Nat) := 48+256*p
def Down (x : Row) (p : Nat) :=
  ∃ u, Split.Locked u ∧ Rightmost x u (-(gap p:Int))

variable {x : Row} {k r q c s p : Nat}

theorem Open.switch (h : Open x k r 0) : Ride x r 0 0 := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨u,Drift.fromZero g.main,?_⟩
  rwa [show -(lag r 0 0:Int)=back r by unfold lag back;omega]

theorem Ride.next (h : Ride x (r+1) q c) : Ride (run x 256) r (q+1) c := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨_,g.next,?_⟩
  rw [show -(lag r (q+1) c:Int)= -(lag (r+1) q c:Int)+↑(256:Nat) by unfold lag;omega]
  exact d.after _

theorem Ride.many (h : Ride x r q c) (i : Nat) (a : i≤r) :
    Ride (run x (span i)) (r-i) (q+i) c := by
  induction i with
  | zero => simpa [span,run] using h
  | succ i ih =>
    have g := ih (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at g
    rw [show span (i+1)=span i+256 by unfold span;omega,run_add]
    exact g.next

theorem Ride.shorten (h : Ride x r q c) (lt : s<r) :
    Ride (Recurrent.toggle x (Drift.site s q)) s q (c+(r-s)) := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨_,g.shorten lt,?_⟩
  rw [show lag s q (c+(r-s))=lag r q c by unfold lag;omega]
  have ne : -(lag r q c:Int)≠Drift.site s q := by unfold lag Drift.site Split.line;omega
  constructor
  · rw [Recurrent.toggle,Recurrent.toggle,if_neg ne,if_neg ne]
    exact d.1
  intro j hj
  rw [Recurrent.toggle,Recurrent.toggle,d.2 _ hj]

theorem Ride.report (h : Ride x r q c) : First x (lag r q c+9) := by
  obtain ⟨u,g,d⟩ := h
  have late (t : Nat) (a : 13≤t) : Split.Locked (run u t) := by
    cases q
    · rw [show t=13+(t-13) by omega,run_add]
      exact g.toZero.lock.many _
    exact g.lock.many _
  constructor
  · have a := d.after (lag r q c+9)
    rw [show -(lag r q c:Int)+↑(lag r q c+9:Nat)=9 by omega] at a
    exact Return.report a (late _ (by unfold lag;omega))
  intro t lt
  rw [same (d.after t) (by omega)]
  by_cases a : 13≤t
  · exact quiet (late t a)
  cases q
  · exact early g.toZero _ (by omega)
  exact quiet (g.lock.many t)

theorem Ride.release (h : Ride x 0 q c) : Down (run x 16) (q+2*c) := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨run u 16,?_,?_⟩
  · cases q
    · rw [show 16=13+3 by rfl,run_add]
      exact g.toZero.lock.many _
    exact g.lock.many _
  rw [show -(gap (q+2*c):Int)= -(lag 0 q c:Int)+↑(16:Nat) by unfold lag gap;omega]
  exact d.after _

theorem Down.report (h : Down x p) : First x (gap p+9) := by
  obtain ⟨u,g,d⟩ := h
  constructor
  · have a := d.after (gap p+9)
    rw [show -(gap p:Int)+↑(gap p+9:Nat)=9 by omega] at a
    exact Return.report a (g.many _)
  intro t lt
  rw [same (d.after t) (by omega)]
  exact quiet (g.many t)

theorem Down.after (h : Down x p) (j : Nat) (ok : j≤p) :
    Down (run x (span j)) (p-j) := by
  obtain ⟨u,g,d⟩ := h
  refine ⟨_,g.many (span j),?_⟩
  rw [show -(gap (p-j):Int)= -(gap p:Int)+↑(span j) by unfold gap span;omega]
  exact d.after _

theorem Open.clear {y : Nat} (h : Open x k r y) (t : Nat) (e : t<11) :
    ¬alarm.fires (run x t) := by
  cases y
  · exact h.switch.report.2 _ (by unfold lag;omega)
  cases r
  · exact h.strict.2 _ e
  exact h.silent _ (by omega)

theorem timing (k r y : Nat) (a : r≤k) :
    First (seed k r y) (512*r+if r<y then 11 else 73) := by
  have h := setup k r y a
  have base (i : Nat) (a : i≤r) (b : i≤y) :
      Open (run (seed k r (y)) (512*i)) k (r-i) (y-i) := h.many i a b
  let n := min r (y)
  have u : First (run (seed k r (y)) (512*n))
      (512*(r-n)+if r<y then 11 else 73) := by
    have g := base n (by unfold n;omega) (by unfold n;omega)
    split
    · rw [show r-n=0 by unfold n;omega,show y-n=y-n-1+1 by unfold n;omega] at g
      rw [show r-n=0 by unfold n;omega]
      exact g.strict
    rw [show y-n=0 by unfold n;omega] at g
    rw [show 512*(r-n)+73=lag (r-n) 0 0+9 by unfold lag;omega]
    exact g.switch.report
  rw [show 512*r=512*n+512*(r-n) by unfold n;omega,Nat.add_assoc]
  constructor
  · rw [run_add];exact u.1
  intro t lt
  by_cases p : t<512*n
  · let i := t/512
    have b : i<n := by unfold i;omega
    have g := base i (by unfold n at b;omega) (by unfold n at b;omega)
    rw [show r-i=r-i-1+1 by unfold n at b;omega,
        show y-i=y-i-1+1 by unfold n at b;omega] at g
    rw [show t=512*i+t%512 by unfold i;omega,run_add]
    exact g.silent _ (by omega)
  rw [show t=512*n+(t-512*n) by omega,run_add]
  exact u.2 _ (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
