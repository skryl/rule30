import Rule30.CouplerSealColumn

/-! Exact upper bound on distinguishing the one-column traces
of any two specified candidates. It grows with extension of the
input patch and with the wake delays. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)

variable (P : Word) {u w : Word} {t v : Nat}

def bound (u w : Word) (t v : Nat) := max (width P u t) (width P w v)+143

theorem separate (h : ∀j≤bound P u w t v,record P u t j=record P w v j) :
    seen P u t=seen P w v := by
  apply Classical.byContradiction
  intro l
  obtain ⟨i,n,a⟩ := exists_rightmost (r:=0) l
    (fun j y => (right P u t j y).trans (right P w v j y).symm)
  have e : i≤0 := Int.le_of_not_gt (fun e =>
    n ((right P u t i e).trans (right P w v i e).symm))
  have r : -i≤↑(bound P u w t v) := by
    apply Int.le_of_not_gt
    intro g
    unfold bound width at g
    have b := a (i+143) (by omega)
    rw [left _ _ _ _ (by omega),left _ _ _ _ (by omega)] at b
    apply n
    rw [left _ _ _ _ (by omega),left _ _ _ _ (by omega),
      same (j:=47+(i+143)+tip P u+40*↑t) (by omega),
      same (i:=47+i+tip P w+40*↑v) (j:=47+(i+143)+tip P w+40*↑v) (by omega)]
    exact b
  have f := (Rightmost.after ⟨n,a⟩ (-i).toNat).1
  rw [show i+↑(-i).toNat=0 by omega] at f
  have q := h (-i).toNat (by omega)
  rw [measured,measured] at q
  exact f q

theorem identify (h : ∀j≤bound P u w t v,record P u t j=record P w v j) :
    u=w ∧ t=v := by
  have r := separate P h
  have a : run ((code P).row u) t=
      slide (run ((code P).row w) v) (tip P w+↑v-(tip P u+↑t)) := by
    funext i
    have e := congrFun r (i-(tip P u+↑t))
    rw [seen,seen,slide,slide,Int.sub_add_cancel,
      show i-(tip P u+↑t)+(tip P w+↑v)=i+(tip P w+↑v-(tip P u+↑t)) by omega] at e
    exact e
  obtain ⟨f,g,_⟩ := unique P a
  exact ⟨f,g⟩

theorem replay (h : ∀j,record P u t j=record P w v j) : u=w ∧ t=v :=
  identify P fun j _ => h j

end Rule30.Coupler.Seal
