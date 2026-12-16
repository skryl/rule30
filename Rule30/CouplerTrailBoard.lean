import Rule30.CouplerTrailEcho

/-! The physical receiver on an arbitrary label with a two-bit
comparison. All three inputs vary inside the same fixed exteriors. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

def center (w : Word) (a b : Bool) (r : Nat) := Terminal.ray (depth w a b r)-q.tap (rankAt w.length+1)
def upper (w : Word) (a b : Bool) (r : Nat) : Row := fun i =>
  install source 0 (input w a b) (i-center w a b r)
def row (w : Word) (a b : Bool) (r : Nat) := socket (upper w a b r) (depth w a b r)
def extent (w : Word) (a b : Bool) (r : Nat) := (center w a b r+stop source+1-site 0).toNat
def bit (u : Word) (i : Nat) := (u[i]?).getD false
def code (r : Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (extent (u.drop 2) (bit u 0) (bit u 1) r) =>
    row (u.drop 2) (bit u 0) (bit u 1) r (site 0+↑i.val)

variable (w : Word) (a b : Bool) (r : Nat)

theorem receives (i : Int) (l : q.tap (rankAt w.length+1)≤i) :
    row w a b r (center w a b r+i)=install source 0 (input w a b) i := by
  have z := Terminal.retained (upper w a b r) (depth w a b r) 0 (center w a b r+i)
    (by unfold center;omega)
  change row w a b r (center w a b r+i)=install source 0 (input w a b)
    (center w a b r+i-center w a b r) at z
  rwa [show center w a b r+i-center w a b r=i by omega] at z

theorem corridor : Clear (row w a b r) (5*depth w a b r) := Corridor.generated _ _ (timings w a b r).1

def mount : Mount source (input w a b) where
  x := row w a b r
  n := 0
  d := center w a b r
  k := (rankAt w.length+1)
  armed := (corridor w a b r).start.ready.armed
  keep := receives w a b r
  gap := by change site 0≤center w a b r+q.tap (rankAt w.length+1)
            unfold center Terminal.ray pin site edge length
            omega

theorem outsideRight (i : Int) (l : center w a b r+stop source<i) :
    row w a b r i=false := by
  have g := q.geometry (rankAt w.length+1)
  have e : q.source= -2 := rfl
  have t : q.tap (rankAt w.length+1)≤i-center w a b r := by unfold Queue.stop at l;omega
  have f := receives w a b r _ t
  rw [show center w a b r+(i-center w a b r)=i by omega] at f
  rw [f]
  exact Queue.outside _ _ _ (.inr (by omega))

theorem encoded : (code r).row (a::b::w)=row w a b r := by
  funext i
  rw [Encoding.row]
  simp only [code,bit,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some, List.drop_succ_cons,List.drop_zero]
  split
  · rename_i l
    rw [(corridor w a b r).start.1 i l]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [outsideRight _ _ _ _ _ (by unfold extent at l;omega)]
  simp [Watched.code,Period.read]

theorem physical (i : Nat) (h : live source (input w a b) i) (j : Int) :
    run (row w a b r) (moment (records w a b) i) (center w a b r+j+↑(moment (records w a b) i))=
      (mount w a b r).clock.deck (3*i) (atStep w a b i) j := by
  have z := Mount.installed (mount w a b r) (elapsed source (input w a b) i) j
  rw [(Focus.Path.reaches h).2] at z
  exact z.symm

theorem retained (s : Nat) (i : Int) (l : q.tap (rankAt w.length+1)≤i) :
    run (row w a b r) (q.P*s) (center w a b r+i+↑(q.P*s:Nat))=
      q.stream (launch 0 (input w a b)+s) i :=
  ((mount w a b r).running (q.P*s) i).symm.trans ((mount w a b r).splice.preserved s _ l)

end Rule30.Coupler.Corridor.Trail
