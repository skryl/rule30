import Rule30.ForwardKnockOrigin

/-!
During every actual write there is exactly one first return after
the arm pulse. The front reads 01 then. The following return
restores the full front clock independently of the choice of speed.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (data budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast scale level)
open ForwardRhythm (Track Active Edge Write Trip Signal outbound gain rest width unit)
open ForwardLocal (now within less)
open ForwardBeat (see clear)

def Check (d : Nat) (z : Edge) (x : Desk) (i : Int) (b : Bool) (t : Nat) :=
  ∃ u, Trip d z 0 2 (outbound b) (now d x) u ∧ Follow d z x i b u t

variable {p : Program} {d n O t r u : Nat} {b : Bool} {i : Int} {x : Desk}
  {z y : Edge} {w : Word}

theorem Check.unique (h : Check d z x i b t) (f : Check d z x i b r) : t=r := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,c,k⟩ := f
  obtain rfl := a.unique c
  exact e.unique k

theorem Check.first (h : Check d z x i b t) (v : Signal d z 1 r) :
    ∃ a y m, Signal d z 0 a ∧ y=2*↑(a-now d x)+outbound b*↑(r-a) ∧
      m=i+multiple x*y ∧ First r t (pass r y 2) (pass r m (multiple x*2)) := by
  obtain ⟨_,a,e⟩ := h
  exact e.first a v

theorem range (d n : Nat) (w : Word) : 0<budget d (unit n) ∧
    budget d (unit n)≤budget d (scale n w) := by
  have h := less d (show 0<unit n from Nat.two_pow_pos _)
  rw [budget,Nat.mul_zero] at h
  refine ⟨h,within _ ?_⟩
  exact Nat.pow_le_pow_right (by decide) (show 3*n≤level n w by unfold level Queue.limit;omega)

theorem interval (g : Track p O n w z) (h : Active p O true n w x i) (a : Held p n x)
    (v : Trip (data p).length z 0 2 (outbound b) (now (data p).length x) u) :
    ∃ t, Check (data p).length z x i b t ∧ see (data p).length x t=clear ∧ t<u := by
  let d := (data p).length
  let U := budget d (unit n)
  let Q := budget d (scale n w)
  let s := now d x
  obtain ⟨j,m⟩ := h.between
  obtain ⟨v',_⟩ := g.trips b j m (show s+gain b*Q=s+gain b*Q from rfl)
    (show s+gain b*Q+rest b*Q=s+gain b*Q+rest b*Q from rfl)
  have e := v.unique v'
  obtain ⟨r,f,l⟩ := g.signal 1
  obtain ⟨q,y⟩ := range d n w
  have z' := g.early
  let t := u-lead x*U
  have a' : 2≤lead x ∧ lead x≤4 := by unfold lead;split <;> omega
  have c : 0<lead x*U ∧ lead x*U≤4*Q :=
    ⟨Nat.mul_pos (by omega) q,Nat.mul_le_mul a'.2 y⟩
  have k : 64*Q≤gain b*Q := Nat.mul_le_mul_right _ (by cases b <;> decide)
  have t' : r<t ∧ t+lead x*U=u ∧ t<u ∧ now d x≤t := by
    unfold t
    unfold s Q d at *
    omega
  refine ⟨t,⟨u,v,?_⟩,a.pick h b (t'.2.1.trans e) t'.2.2.2,t'.2.2.1⟩
  rw [h.clock]
  exact follow v f t'.1 t'.2.1 t'.2.2.1

end Rule30.ForwardKnock
