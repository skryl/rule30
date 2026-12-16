import Rule30.QueueDialCommonFilm

/-! Connect the film to ordinary Rule 30 evolution on the shared
physical board. No strobe is used by the strip test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
open Vote (Bits)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)
open Tower.Sentry.Canal.Edge (recoverTop)

private theorem walkAdd (x u z : Nat) :
    Ray.walk x (u+z)=Ray.walk (Ray.walk x u) z := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.add_succ,Ray.walk,ih,Ray.walk]

private theorem sync : Ray.walk seed (112*Tri.duration anchor)=Tri.code anchor>>>23 := by
  have h : Ray.walk 0x35f6f5ee5d0c78d (2^21)=0x35f6f5ee5d0c78c := Tri.low anchor
  have f (n : Nat) : Ray.walk seed (2772816+4194304*n)=0x35f6f5ee5d0c78d := by
    induction n with
    | zero => exact reaches
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,walkAdd,ih,show 4194304=2^21+2^21 by decide,
        walkAdd,h,returns]
  rw [show 112*Tri.duration anchor=2772816+4194304*12 by decide]
  exact f _

theorem top : Fast.Top core.x pin seed := by
  have g : Tower.Sentry.Canal.Edge.Finite core.x := by
    rw [basis]
    exact (Tower.Sentry.Canal.Edge.bounded (Tri.header anchor)).run _
  apply recoverTop (t:=112*Tri.duration anchor) g
  intro i
  rw [frame,atAnchor,show pin+↑i+↑(112*Tri.duration anchor:Nat)=
    Tri.d+1+↑(23:Nat)+↑i by unfold pin;omega,sync]
  exact ((Tri.installed anchor).higher 23) i

private theorem high (t i : Nat) (l : 58≤i) :
    (Ray.walk seed t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : seed<2^58)
      (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

private def x : Row := fun i => seed.testBit i.toNat

private theorem east : Fast.Top x 0 seed := by intro i;simp [x]

private theorem fits : grid.Fits x 58 := by
  constructor
  · intro i l u
    have b : grid.col i=0 := by
      rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> rfl
    rw [b,Nat.zero_testBit,show grid.top=59 from rfl,
      show (↑(59:Nat):Int)-↑i=0+↑(59-i:Nat) by omega,east.run]
    exact high u _ (by omega)
  · intro i l
    change seed.testBit (↑(59:Nat)-↑(i+2:Nat):Int).toNat=seed.testBit (57-i)
    congr 1
    omega
  exact equations

theorem observed (t i : Nat) (l : i<58) :
    frame core.x t (pin+↑i)=(film i).testBit (t%span) := by
  have a := fits.read t (59-i) (by omega)
  rw [show grid.top=59 from rfl,show (↑(59:Nat):Int)-↑(59-i:Nat)=0+↑i by omega,
    east.run] at a
  rw [top.run]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Common
