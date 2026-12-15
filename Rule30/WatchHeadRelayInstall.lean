import Rule30.WatchHeadRelayEvent

/-!
A finite input compiler on a blank left background and the
same 450-site right background as the four-entry controller.
The first command uses offset zero. The full original input
also appears in the second active word.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadRom (launch background)
open Plan (Target)

def rank (p : Target) (u : Word) := launch 0 (encode (size p) u)
def initialTime (p : Target) (u : Word) := cadence p u*rank p u+1
def left (p : Target) (u : Word) := edge p u (initialTime p u)
def right (p : Target) (u : Word) := HeadRom.stop (unit p) (16^exponent p u*rank p u)
def initialRow (p : Target) (u : Word) := row p u 0 (encode (size p) u)

def patch (p : Target) (u : Word) :=
  List.ofFn fun i : Fin (right p u-left p u).toNat => initialRow p u (left p u+↑i.val)

def encoding (p : Target) : Encoding where
  left := Watched.code.right
  right := background
  start := left p
  data := patch p

theorem starts (p : Target) (u : Word) :
    initialRow p u=Ruler.frame (seed p u (unit p)) (initialTime p u) := by
  rw [initialRow,row,view,age,first,Nat.add_zero];rfl

theorem blank (p : Target) (u : Word) (i : Int) (a : i<left p u) :
    initialRow p u i=false := by
  rw [starts]
  exact (edgeAt p u (unit p) (initialTime p u)).2 i a

theorem tail (p : Target) (u : Word) (n : Nat) :
    initialRow p u (right p u+↑n)=background.read n := by
  have g : 0≤right p u+↑n := by unfold right HeadRom.stop HeadRom.lane;omega
  rw [starts,inner _ _ _ _ _ (by omega),HeadBeacon.upper _ _ _ _ g,
    initialTime,cadence,HeadBeacon.pace,Nat.mul_assoc]
  exact HeadRom.high _ _ _

theorem installed (p : Target) (u : Word) : (encoding p).row u=initialRow p u := by
  funext i
  rw [Encoding.row]
  change (if i<left p u then Watched.code.right.read (left p u-i-1).toNat else
    let k := (i-left p u).toNat
    if h : k<(patch p u).length then (patch p u).get ⟨k,h⟩
    else background.read (k-(patch p u).length))=initialRow p u i
  split
  · rename_i a
    rw [blank _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left p u+↑(i-left p u).toNat=i by omega]
  rename_i a
  have l : left p u<right p u := by
    unfold left edge HeadBeacon.tip right HeadRom.stop HeadRom.lane
    omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←tail p u,
    show right p u+↑((i-left p u).toNat-(right p u-left p u).toNat:Nat)=i by omega]

def bound (p : Target) (u : Word) := (-(left p u)).toNat

theorem covered (p : Target) (u : Word) : Span.covers ((encoding p).row u) (bound p u) := by
  rw [installed]
  intro i l
  exact blank _ _ _ (by unfold bound at l;omega)

theorem running (p : Target) (u : Word) (s : Nat) :
    Ruler.frame ((encoding p).row u) s=
      Ruler.frame (seed p u (unit p)) (cadence p u*rank p u+s+1) := by
  rw [installed,starts,←Ruler.add,initialTime,Nat.add_right_comm _ 1 s]

end Rule30.HeadRelay
