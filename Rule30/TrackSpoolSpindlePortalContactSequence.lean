import Rule30.TrackSpoolSpindlePortalContactArray

/-!
A common launch condition, allowing the same register test either
after a fixed preparation or after arbitrarily many carry visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadContact (Clear)
variable {v : List Op} {k n d : Nat} {a : Bool} {w : Tape}

structure Open (v : List Op) (k n : Nat) : Prop where
  valid : ∀a,Restart.Valid v (0,a)
  timing : ∀a,Board.count v a=k+a.toNat
  gap : Clear (clock.phase k) (-2) (2*n+1)

def first : List Op := [.add false,.test false]

theorem start (n : Nat) : Open first 0 n := by
  refine ⟨fun _=>⟨trivial,trivial,trivial⟩,?_,?_⟩
  · intro a;cases a <;> rfl
  rw [clock.zero]
  exact fun z _ h=>clock.start.2 z h

theorem late (i m : Nat) : Open (commands i m) (countTo i m) (i/2) := by
  refine ⟨fun a=>(timed (positive i m) a).1,fun a=>(timed (positive i m) a).2,?_⟩
  have e := (bounds i).1
  exact (active i (m+1)).2.1.short (by omega)

def armed (v : List Op) (k n : Nat) (a : Bool) (w : Tape) :=
  Ruler.frame (array v n a w) (Restart.delay v+15*k)

theorem Open.time (h : Open v k n) (a : Bool) : k≤Board.count v a := by
  rw [h.timing];omega

theorem Open.ready (h : Open v k n) (a : Bool) (w : Tape) :
    Signal.Ready (armed v k n a w) := by
  have r := (supplies (h.valid a))
  have u := follow r.1 (r.2 (-3)) (h.time a)
  have d := clock.reset k
  have t := Ruler.same (a:=-3) (fun z l=>natural v n a w l) (Restart.delay v+15*k)
  exact ⟨(t _ (by decide)).trans (by rw [Ruler.add];exact (u _ (by decide) (by decide)).trans ((d _ (by decide)).trans Contact.ready.1)),
    (t _ (by decide)).trans (by rw [Ruler.add];exact (u _ (by decide) (by decide)).trans ((d _ (by decide)).trans Contact.ready.2))⟩

theorem Open.common (h : Open v k n) (w : Tape) :
    ∀z,z<0 → armed v k n false w z=armed v k n true w z := by
  obtain ⟨s,f⟩ := suffix v n w
  have q := release (h.valid false) s
  have t := release (h.valid true) s
  dsimp only at q t
  rw [f,shared] at q t
  suffices j : ∀j,j≤k → ∀z,z<0 → armed v j n false w z=armed v j n true w z from
    j _ (Nat.le_refl _)
  intro j
  unfold armed
  rw [Ruler.add,Ruler.add]
  induction j with
  | zero =>
    intro _ z l
    rw [Nat.mul_zero,Ruler.origin,Ruler.origin]
    exact (q.2 z l).trans (t.2 z l).symm
  | succ j ih =>
    intro u z l
    rw [Nat.mul_succ,Ruler.add,Ruler.add]
    have a : Aligned (Ruler.frame (Ruler.frame (array v n false w) (Restart.delay v)) (15*j))
        (Ruler.frame (Ruler.frame (array v n true w) (Restart.delay v)) (15*j)) z :=
      fun y _ r=>ih (by omega) y r
    exact a.block (q.1.beats j (Nat.lt_of_lt_of_le u (h.time _)))
      (t.1.beats j (Nat.lt_of_lt_of_le u (h.time _))) z (by omega) l

theorem Open.send (h : Open v k n) (a : Bool) (w : Tape) :
    Signal.emitted (armed v k n a w)=(!a) := by
  obtain ⟨s,f⟩ := suffix v n w
  have r := release (h.valid a) s
  dsimp only at r
  rw [f,shared] at r
  have q := h.ready a w
  rw [armed,Ruler.add] at q ⊢
  rw [r.1.issue (h.time a) q,h.timing]
  cases a <;> simp

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
