import Rule30.CouplerReturnTime

/-! A common raw-tape installer for every Track program. Only
the size parameters and the program are used for calibration. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)
open Queue.Flare
open Corridor (Clear)
open Corridor.Terminal (socket pin)

def plateAt (P : Word) := panel (prog P)
def center (P : Word) (q h : Nat) (w : Word) :=
  Corridor.Terminal.ray (depth P q h w)-(plateAt P).tap (rank q h)
def upper (P : Word) (q h : Nat) (w : Word) : Row := fun i =>
  install (prog P) 0 (Weave.input w) (i-center P q h w)
def row (P : Word) (q h : Nat) (w : Word) :=
  socket (upper P q h w) (depth P q h w)
def extent (P : Word) (q h : Nat) (w : Word) :=
  (center P q h w+Queue.stop (prog P)+1-site 0).toNat
def code (P : Word) (q h : Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (extent P q h u) => row P q h u (site 0+↑i.val)

variable (P : Word)

theorem receives (q h : Nat) (w : Word) (i : Int) (l : (plateAt P).tap (rank q h)≤i) :
    row P q h w (center P q h w+i)=install (prog P) 0 (Weave.input w) i := by
  have z := Corridor.Terminal.retained (upper P q h w) (depth P q h w) 0 (center P q h w+i)
    (by unfold center;omega)
  change row P q h w (center P q h w+i)=install (prog P) 0 (Weave.input w)
    (center P q h w+i-center P q h w) at z
  rwa [show center P q h w+i-center P q h w=i by omega] at z

theorem corridor (x : w.length=length q h) :
    Clear (row P q h w) (5*depth P q h w) := Corridor.generated _ _ (fits P x).1

def mount (x : w.length=length q h) : Mount (prog P) (Weave.input w) where
  x := row P q h w
  n := 0
  d := center P q h w
  k := rank q h
  armed := (corridor P x).start.ready.armed
  keep := receives P q h w
  gap := by change site 0≤center P q h w+(plateAt P).tap (rank q h)
            unfold center Corridor.Terminal.ray pin site Corridor.edge Corridor.length
            omega

theorem outsideRight (q h : Nat) (w : Word) (i : Int) (l : center P q h w+Queue.stop (prog P)<i) :
    row P q h w i=false := by
  have g := (plateAt P).geometry (rank q h)
  have e : (plateAt P).source= -2 := rfl
  have t : (plateAt P).tap (rank q h)≤i-center P q h w := by unfold Queue.stop at l;omega
  have f := receives P q h w _ t
  rw [show center P q h w+(i-center P q h w)=i by omega] at f
  rw [f]
  exact Queue.outside _ _ _ (.inr (by omega))

theorem encoded (x : w.length=length q h) : (code P q h).row w=row P q h w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [(corridor P x).start.1 i l]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [outsideRight _ _ _ _ _ (by unfold extent at l;omega)]
  simp [Watched.code,Period.read]

def moment (P w : Word) (i : Nat) :=
  (plateAt P).P*Queue.Flare.Focus.Path.elapsed (prog P) (Weave.input w) i

theorem physical (x : w.length=length q h) (i : Nat) (v : live (prog P) (Weave.input w) i)
    (j : Int) :
    run (row P q h w) (moment P w i) (center P q h w+j+↑(moment P w i))=
      (mount P x).clock.deck (3*i) (atStep P w i) j := by
  have z := Mount.installed (mount P x) (Focus.Path.elapsed (prog P) (Weave.input w) i) j
  rw [(Focus.Path.reaches v).2] at z
  exact z.symm

theorem retained (x : w.length=length q h) (s : Nat) (i : Int)
    (l : (plateAt P).tap (rank q h)≤i) :
    run (row P q h w) ((plateAt P).P*s) (center P q h w+i+↑((plateAt P).P*s:Nat))=
      (plateAt P).stream (age w+s) i :=
  ((mount P x).running ((plateAt P).P*s) i).symm.trans ((mount P x).splice.preserved s _ l)

end Rule30.Coupler.Return
