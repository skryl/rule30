import Rule30.CouplerCorridorFresh
import Rule30.ForwardLoomBobbinBits
import Rule30.CompassQueueFlareFocusPath

/-! An ordinary moving Queue retains all X/Y inputs and two full
generations above a growing corridor. No last launch, exhaustion
decision or precomputed output is an input to this installation. -/
namespace Rule30.Coupler.Corridor.Bobbin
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
set_option maxRecDepth 10000
set_option Elab.async false

def q := panel source
def limitRank (n : Nat) := 45*n+3
def depth (n : Nat) := q.P*2^(60*n+3)
def origin (n : Nat) := splice (depth n)-q.tap (limitRank n)
def supply (u : Word) : Row := fun i => install source 0 (load u) (i-origin u.length)
def row (u : Word) := grow (supply u) (depth u.length)
def width (n : Nat) := (origin n+stop source+1-site 0).toNat
def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data u := List.ofFn fun i : Fin (width u.length) => row u (site 0+↑i.val)

theorem positive : 0<q.P := q.e.positive q.i

theorem room (n : Nat) : 0<depth n := Nat.mul_pos positive (Nat.two_pow_pos _)

variable (u : Word)

theorem receives (i : Int) (h : q.tap (limitRank u.length)≤i) :
    row u (origin u.length+i)=install source 0 (load u) i := by
  have z := keeps (supply u) (depth u.length) 0 (origin u.length+i)
    (by unfold origin;omega)
  change row u (origin u.length+i)=install source 0 (load u)
    (origin u.length+i-origin u.length) at z
  rwa [show origin u.length+i-origin u.length=i by omega] at z

theorem span : Clear (row u) (5*depth u.length) :=
  generated _ _ (room _)

def mount : Mount source (load u) where
  x := row u
  n := 0
  k := limitRank u.length
  d := origin u.length
  armed := (span u).start.ready.armed
  gap := by change site 0≤origin u.length+q.tap (limitRank u.length)
            unfold site origin splice edge length
            omega
  keep := receives u

theorem blank (i : Int) (l : origin u.length+stop source<i) :
    row u i=false := by
  have g := q.geometry (limitRank u.length)
  have a : q.source= -2 := rfl
  have b : q.tap (limitRank u.length)≤i-origin u.length := by unfold Queue.stop at l;omega
  have w := receives u _ b
  rw [show origin u.length+(i-origin u.length)=i by omega] at w
  rw [w]
  exact outside _ _ _ (.inr (by omega))

theorem encoded : code.row u=row u := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [(span u).start.1 i l]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  rw [blank _ _ (by unfold width at l;omega)]
  simp [Watched.code,Period.read]

theorem calibration (j : Nat) (l : j≤limitRank u.length) :
    (mount u).splice.tap j=q.tap j := (mount u).splice.early j l

theorem retained (s : Nat) (i : Int) (l : q.tap (limitRank u.length)≤i) :
    run (row u) (q.P*s) (origin u.length+i+↑(q.P*s:Nat))=
      q.stream (launch 0 (load u)+s) i :=
  ((mount u).running (q.P*s) i).symm.trans ((mount u).splice.preserved s _ l)

end Rule30.Coupler.Corridor.Bobbin
