import Rule30.CouplerSealOrbit

/-! Attach the initial word to the returning frame. The physical
patch still joins the same two exteriors for every input. This
changes the master orbit rather than just its starting point. -/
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

variable (P u : Word)
def label := P ++ true::u
def code : Encoding where
  left := Queue.Flare.Rounds.left
  right := Watched.code.right
  start w := (encode (label P w)).start w
  data w := (encode (label P w)).data w

theorem installed : (code P).row u=setup (label P u) u := by
  apply Eq.trans _ (Current.installed (label P u) u)
  funext i
  rw [Encoding.row,Encoding.row]
  dsimp only [code,Current.encode]
  rfl

def dx := ↑(boot (label P u) u)-offset (label P u) u

theorem trace (t : Nat) : run ((code P).row u) t=
    slide (run (yard (label P u)) (boot (label P u) u+t)) (dx P u) := by
  rw [installed,setup,Current.origin,Clock.row,slideRun,
    show (clock (label P u)).x=yard (label P u) from rfl,←boot,run_add]
  have e (x : Row) (r : Nat) : frame x r=slide (run x r) r := rfl
  rw [e,slideRun]
  funext i
  simp only [slide,dx]
  congr 1
  omega

theorem unique {u w : Word} {t v : Nat} {z : Int}
    (h : run ((code P).row u) t=slide (run ((code P).row w) v) z) :
    u=w ∧ t=v ∧ z=0 := by
  rw [trace,trace] at h
  let a := boot (label P u) u+t
  let b := boot (label P w) w+v
  have g : run (yard (label P u)) a=
      slide (run (yard (label P w)) b) (z+dx P w-dx P u) := by
    funext i
    have e := congrFun h (i-dx P u)
    rw [slide,Int.sub_add_cancel,slide,slide,
      show i-dx P u+z+dx P w=i+(z+dx P w-dx P u) by omega] at e
    exact e
  obtain ⟨c,f,r⟩ := orbit g
  have p := (List.cons.inj (List.append_cancel_left c)).2
  subst w
  unfold a b at f
  exact ⟨rfl,by omega,by omega⟩

end Rule30.Coupler.Seal
