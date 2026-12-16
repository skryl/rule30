import Rule30.TrackSeedNested

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

theorem exactWidth (u : Word) (t i : Nat) (l : 0<t) (g : i≤depth u (level t)) :
    0≤point u i+↑t ∧ point u i+↑t-↑t=point u i := by
  have z := boundAge l
  have y := near u (level t)
  unfold point;omega

/-- After aligning the release of packet one, the flags themselves
are independent of the input. The receiver must also use the startup
selection, which reads the actual time-zero tape. -/
theorem blind {u v : Word} {p q : Wire} (f : Channel u p) (g : Channel v q)
    (a : Nat) (l : 0<a) : p a=q a := by
  have y := (receipt _ _ _ _ l).mp (f a l)
  have z := (receipt _ _ _ _ l).mp (g a l)
  have x := Bool.eq_iff_iff.mpr (y.2.1.trans z.2.1.symm)
  have b := Bool.eq_iff_iff.mpr (y.2.2.trans z.2.2.symm)
  exact (show ∀a b : Message,a.high=b.high → a.fresh=b.fresh → a=b by
    intro a b;cases a;cases b;simp;exact And.intro) _ _ x b

theorem inject {u v : Word} (h : body u=body v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => rw [Queue.body,Queue.body] at h;omega
  | cons a u ih =>
    cases v with
    | nil => rw [Queue.body,Queue.body] at h;omega
    | cons b v =>
      rw [Queue.body,Queue.body] at h
      cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;>
        first | omega | (congr 1;exact ih (v:=v) (by omega))

theorem distinguish {u v : Word} {a b : Nat} (x : FirstAge u a) (y : FirstAge v b)
    (e : a=b) : u=v := by
  rw [(activated ..).mp x,(activated ..).mp y] at e
  rw [epoch,epoch,Queue.formula,Queue.formula] at e
  exact inject (by omega)

end Rule30.TrackSeed
