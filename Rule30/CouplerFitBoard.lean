import Rule30.CouplerFitFirst

/-! The installer accepts a raw initial tape. No comparison
input, label or launch schedule is passed separately. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

def depth (w : Word) (r : Nat) := depthAt (index w) (launch 0 w) r
def duration (w : Word) (r : Nat) := elapsedAt (index w) (launch 0 w) r

theorem valid (w : Word) (r : Nat) : 0<depth w r ∧ length (depth w r)=q.P*duration w r := by
  rw [Bobbin.period]
  exact calibration _ _ r (size w).2

def center (w : Word) (r : Nat) := Terminal.ray (depth w r)-q.tap (rankAt (index w)+1)
def upper (w : Word) (r : Nat) : Row := fun i =>
  install source 0 w (i-center w r)
def row (w : Word) (r : Nat) := socket (upper w r) (depth w r)
def extent (w : Word) (r : Nat) := (center w r+stop source+1-site 0).toNat
def code (r : Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (extent u r) =>
    row u r (site 0+↑i.val)

variable (w : Word) (r : Nat)

theorem receives (i : Int) (l : q.tap (rankAt (index w)+1)≤i) :
    row w r (center w r+i)=install source 0 w i := by
  have z := Terminal.retained (upper w r) (depth w r) 0 (center w r+i)
    (by unfold center;omega)
  change row w r (center w r+i)=install source 0 w
    (center w r+i-center w r) at z
  rwa [show center w r+i-center w r=i by omega] at z

theorem corridor : Clear (row w r) (5*depth w r) := Corridor.generated _ _ (valid w r).1

def mount : Mount source w where
  x := row w r
  n := 0
  d := center w r
  k := (rankAt (index w)+1)
  armed := (corridor w r).start.ready.armed
  keep := receives w r
  gap := by change site 0≤center w r+q.tap (rankAt (index w)+1)
            unfold center Terminal.ray pin site edge length
            omega

theorem outsideRight (i : Int) (l : center w r+stop source<i) :
    row w r i=false := by
  have g := q.geometry (rankAt (index w)+1)
  have e : q.source= -2 := rfl
  have t : q.tap (rankAt (index w)+1)≤i-center w r := by unfold Queue.stop at l;omega
  have f := receives w r _ t
  rw [show center w r+(i-center w r)=i by omega] at f
  rw [f]
  exact Queue.outside _ _ _ (.inr (by omega))

theorem encoded : (code r).row w=row w r := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [(corridor w r).start.1 i l]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [outsideRight _ _ _ (by unfold extent at l;omega)]
  simp [Watched.code,Period.read]

theorem physical (i : Nat) (h : live source w i) (j : Int) :
    run (row w r) (q.P*elapsed source w i) (center w r+j+↑(q.P*elapsed source w i:Nat))=
      (mount w r).clock.deck (3*i) (line source w i) j := by
  have z := Mount.installed (mount w r) (elapsed source w i) j
  rw [(Focus.Path.reaches h).2] at z
  exact z.symm

theorem retained (s : Nat) (i : Int) (l : q.tap (rankAt (index w)+1)≤i) :
    run (row w r) (q.P*s) (center w r+i+↑(q.P*s:Nat))=
      q.stream (launch 0 w+s) i :=
  ((mount w r).running (q.P*s) i).symm.trans ((mount w r).splice.preserved s _ l)

end Rule30.Coupler.Corridor.Fit
