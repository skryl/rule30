import Rule30.CopperAltoStep

/-! If two pulse orders first disagree at round n, their rightmost difference is precisely −3−524288 n. A shared western supply cannot encode two pulse schedules by varying an eastern input. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def wire (n : Nat) : Int := -3-↑(524288*n)

theorem stock_before (e : ∀k<i,u k=v' k) {j : Int} (l : wire i<j) (a : j<0) :
    stock u j=stock v' j := by
  induction i generalizing u v' j with
  | zero =>
    rw [fixed u _ a,fixed v' _ a,load,load,Meter.setPin,Meter.setPin,
      if_neg (show j≠ -3 by unfold wire at l;omega),if_neg (by unfold wire at l;omega)]
    apply Meter.blockSame a
    intro r b c
    unfold wire at l
    omega
  | succ i ih =>
    rw [fixed u _ a,fixed v' _ a,e 0 (by omega)]
    apply load_same _ a
    intro r b c
    apply ih _ _ c
    · intro k d
      exact e _ (by omega)
    unfold wire at *
    omega

theorem east (e : ∀k<i,u k=v' k) (j : Int) (l : wire i<j) :
    seed u j=seed v' j := by
  by_cases a : j<0
  · exact ((begins u).base _ a).trans ((stock_before e l a).trans ((begins v').base _ a).symm)
  rw [seed,seed,HiddenTile.Holly.Home.Nine.place,HiddenTile.Holly.Home.Nine.place,
    if_neg a,if_neg a]

theorem first_wire (e : ∀k<i,u k=v' k) :
    (stock u (wire i) ^^ stock v' (wire i))=(u i ^^ v' i) := by
  have a := Routing.Op.edge (seed u) (seed v') (524288*i) (-3) (east e)
  have q : wire i<0 := by unfold wire;omega
  rw [←frame,←frame,physical (begins u),physical (begins v'),
    show (-3:Int)-↑(524288*i)=wire i from rfl,(begins u).base (wire i) q,(begins v').base (wire i) q] at a
  refine a.symm.trans ?_
  cases u i <;> cases v' i <;> rfl

theorem before_iff :
    (∀k<i,u k=v' k) ↔ ∀j,wire i<j → j<0 → stock u j=stock v' j := by
  refine ⟨fun e _ l a => stock_before e l a,?_⟩
  intro h k l
  have e : frame (seed u) k (-3)=frame (seed v') k (-3) := by
    apply light_cone
    intro j a _
    by_cases b : j<0
    · rw [(begins u).base _ b,(begins v').base _ b,h _ (by unfold wire;omega) b]
    rw [seed,seed,HiddenTile.Holly.Home.Nine.place,HiddenTile.Holly.Home.Nine.place,
      if_neg b,if_neg b]
  rw [physical (begins u),physical (begins v')] at e
  exact Bool.not_inj e

theorem separate (h : ready x u m) {s : Meter.Slot} (g : ready y v' s)
    (same : LeftEq x y) : u=v' := by
  funext n
  refine (before_iff (i:=n+1) (u:=u) (v':=v')).mpr ?_ n (by omega)
  intro i _ hi
  exact (h.base _ hi).symm.trans ((same _ hi).trans (g.base _ hi))

end Rule30.Copper.Alto
