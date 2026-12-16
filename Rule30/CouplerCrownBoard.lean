import Rule30.CouplerCrownTime

/-! The original moving source is retained through the tap used for
command 62. The clock below it is fitted once at installation. -/
namespace Rule30.Coupler.Corridor.Crown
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

def center (a b : Bool) (r : Nat) := Terminal.ray (depth a b r)-q.tap 187
def upper (a b : Bool) (r : Nat) : Row := fun i =>
  install source 0 (input a b) (i-center a b r)
def row (a b : Bool) (r : Nat) := socket (upper a b r) (depth a b r)
def width (a b : Bool) (r : Nat) := (center a b r+stop source+1-site 0).toNat
def bit (u : Word) (i : Nat) := (u[i]?).getD false
def code (r : Nat) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (width (bit u 0) (bit u 1) r) =>
    row (bit u 0) (bit u 1) r (site 0+↑i.val)

variable (a b : Bool) (r : Nat)

theorem receives (i : Int) (l : q.tap 187≤i) :
    row a b r (center a b r+i)=install source 0 (input a b) i := by
  have z := Terminal.retained (upper a b r) (depth a b r) 0 (center a b r+i)
    (by unfold center;omega)
  change row a b r (center a b r+i)=install source 0 (input a b)
    (center a b r+i-center a b r) at z
  rwa [show center a b r+i-center a b r=i by omega] at z

theorem corridor : Clear (row a b r) (5*depth a b r) := generated _ _ (span ..)

def mount : Mount source (input a b) where
  x := row a b r
  n := 0
  d := center a b r
  k := 187
  armed := (corridor a b r).start.ready.armed
  keep := receives a b r
  gap := by change site 0≤center a b r+q.tap 187
            unfold center Terminal.ray pin site edge length
            omega

theorem outsideRight (i : Int) (l : center a b r+stop source<i) :
    row a b r i=false := by
  have g := q.geometry 187
  have e : q.source= -2 := rfl
  have t : q.tap 187≤i-center a b r := by unfold Queue.stop at l;omega
  have w := receives a b r _ t
  rw [show center a b r+(i-center a b r)=i by omega] at w
  rw [w]
  exact Queue.outside _ _ _ (.inr (by omega))

theorem encoded : (code r).row [a,b]=row a b r := by
  funext i
  rw [Encoding.row]
  simp only [code,bit,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  split
  · rename_i l
    rw [(corridor a b r).start.1 i l]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [outsideRight _ _ _ _ (by unfold width at l;omega)]
  simp [Watched.code,Period.read]

theorem physical (i : Nat) (h : live source (input a b) i) (j : Int) :
    run (row a b r) (moment (records a b) i) (center a b r+j+↑(moment (records a b) i))=
      (mount a b r).clock.deck (3*i) (atStep a b i) j := by
  have z := Mount.installed (mount a b r) (elapsed source (input a b) i) j
  rw [(Focus.Path.reaches h).2] at z
  exact z.symm

theorem retained (s : Nat) (i : Int) (l : q.tap 187≤i) :
    run (row a b r) (q.P*s) (center a b r+i+↑(q.P*s:Nat))=
      q.stream (launch 0 (input a b)+s) i :=
  ((mount a b r).running (q.P*s) i).symm.trans ((mount a b r).splice.preserved s _ l)

end Rule30.Coupler.Corridor.Crown
