import Rule30.DoubleRelayBobbinTrackPostTocsinPeriod

/-! The port value chooses one of two physical highs across the
whole wait interval. Both slots are located from the column itself. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

def point (d : Order) (v : Bool) := if v then 165389 else 199633+17982*d.waits

def Ring (x : Row) (e t : Nat) :=
  ∃s,Cue.Break x e s ∧ run x t (-884)=true ∧
    (t=s+150868 ∨ ∃j,ReadyAt x s j ∧ t=s+185112+17982*j)

variable {x y : Row} {v a : Bool} {d : Order} {k e t : Nat}

theorem weak (g : Armed x (issue k y) (turn 6 (pending v))) :
    run x 2115 (-884)= !v := by
  have h := Beacon.hears (r:=reader) (n:=Apex.distance k) (y:=Apex.supply (carry k y))
    (t:=2115) g (far k) (by omega)
  exact h.trans (by cases v <;> decide +kernel)

theorem other (g : Armed x (arm a y) (pending v)) :
    run x 19323 (-884)= !v := by
  change run x (Apex.period 6+2115) (-884)=_
  rw [run_add]
  cases a
  · change Armed x (issue 6 (issue 1 (issue 3 (back 15 y)))) _ at g
    exact weak (returned g)
  change Armed x (issue 6 (issue 2 (issue 3 (back 14 y)))) _ at g
  exact weak (returned g)

theorem pair (g : gate x (lay d y) v) :
    run x 165389 (-884)=v ∧ run x (199633+17982*d.waits) (-884)= !v := by
  have h := driven (y:=order d y) g
  have q := other (a:=d.invert) (y:=y) (paused (k:=d.waits) h)
  rw [←run_add,←run_add,
    show 180310+(17982*d.waits+19323)=199633+17982*d.waits by omega] at q
  exact ⟨(detected (y:=order d y) g).2,q⟩

theorem ring (g : gate x (lay d y) v) (l : e≤14521) : Ring x e t ↔ t=point d v := by
  have h := pair g
  have r := waitFrom (y:=order d y) g e l
  constructor
  · rintro ⟨s,q,j,o⟩
    rw [(r s).mp q] at o
    rcases o with u|⟨i,b,u⟩
    · subst t
      have a : v=true := h.1.symm.trans j
      rw [point,a]
      rfl
    rw [(waited g i).mp b] at u
    subst t
    have a : (!v)=true := h.2.symm.trans j
    cases v <;> simp_all [point]
  rintro rfl
  refine ⟨14521,(r _).mpr rfl,?_,?_⟩
  · cases v
    · exact h.2
    exact h.1
  cases v
  · exact Or.inr ⟨d.waits,(waited g _).mpr rfl,rfl⟩
  exact Or.inl rfl

theorem before (d : Order) (v : Bool) : point d v+51215≤duration d := by
  cases v <;> simp [point,duration] <;> omega

def separation (u t : Nat) := u-t+(t-u)

theorem apart (d : Order) (v : Bool) :
    separation (point d v) (point d (!v))=34244+17982*d.waits := by
  cases v <;> simp [separation,point] <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
