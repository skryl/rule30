import Rule30.CouplerTideVeto

/-! A common finite patch interval for both inputs. The installer
uses only the input width parameter and its initial Binary age.
The starting location, western period and blank east are fixed. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false


def sizeKey (w : Word) := (w.length-1)/4

def east (n : Nat) (empty : Bool) :=
  pin n empty-↑(date n empty)-seed.tap (rank n empty+1)+10

def patch (empty : Bool) (w : Word) : Row :=
  let n := sizeKey w
  Dispatch.board seed (offset n) (rank n empty) (base n true) (duration n empty)
    (Binary.age 0 w)

def build (endAt : Word → Int) (row : Word → Row) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (endAt w-site 0).toNat => row w (site 0+↑i.val)

def code (empty : Bool) := build (fun w => east (sizeKey w) empty) (patch empty)

variable (n : Nat) (empty b : Bool)

theorem sizeInput : sizeKey (tape n b)=n := by
  cases b
  · rw [sizeKey,gap,List.length_append,length,show [false].length=1 from rfl];omega
  rw [sizeKey,length];omega

theorem assembly : patch empty (tape n b)=board n empty b := by
  rw [patch,sizeInput]
  rfl

theorem west : Base (board n empty b) (site 0) 47 :=
  (Dispatch.ready seed (offset n) (rank n empty) (base n true) (duration n empty)
    (base n b) (enough n empty).1).1

theorem dark (i : Int) (h : east n empty≤i) : board n empty b i=false := by
  let c := Dispatch.source seed (offset n) (rank n empty) (base n true) (duration n empty)
    (base n b)
  have g : c.tap (rank n empty+1)=seed.tap (rank n empty+1) := by
    unfold c Dispatch.source Dispatch.turn
    rw [Focus.location,Focus.location]
  have v : c.tap (rank n empty+1)≤9 := by
    rw [g,Clock.tap,show seed.d=9 from rfl]
    omega
  have p : Focus.pos c (11*duration n empty)=pin n empty-↑(date n empty) := by
    rw [pin,Dispatch.pin,←launch]
    rfl
  rw [east,←g] at h
  change Focus.board c (11*duration n empty) (rank n empty) i=false
  rw [Focus.before _ _ _ _ (by omega),Focus.shift,p]
  let r := i+(c.tap (rank n empty+1)-(pin n empty-↑(date n empty)))
  have l : 10≤r := by unfold r;omega
  change (Dispatch.turn seed (offset n) (rank n empty)).row _ r=false
  rw [Clock.fixed _ _ _ (by change (9:Int)≤r;omega)]
  change seed.row _ r=false
  rw [Clock.fixed _ _ _ (by change (9:Int)≤r;omega)]
  change Rounds.install 0 1 r=false
  rw [Rounds.install,if_neg (by unfold site;omega),show 1=(2:Nat)^0 by decide,
    Nat.testBit_two_pow,decide_eq_false (by unfold site;omega)]

private theorem buildRow (endAt : Word → Int) (row : Word → Row) (w : Word)
    (a : Base (row w) (site 0) 47) (z : ∀ i≥endAt w,row w i=false) :
    (build endAt row).row w=row w := by
  funext i
  rw [Encoding.row]
  dsimp only [build]
  split
  · rename_i h
    rw [a _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [z i (by omega)]
  simp [Watched.code,Period.read]

private theorem bridge (endAt : Word → Int) (row : Word → Row) (w : Word) (x : Row) (r : Int)
    (e : endAt w=r) (p : row w=x) (a : Base x (site 0) 47) (z : ∀ i≥r,x i=false) :
    (build endAt row).row w=x :=
  (buildRow endAt row w (by rw [p];exact a) (by rw [p,e];exact z)).trans p

theorem installed : (code empty).row (tape n b)=board n empty b :=
  bridge (fun w => east (sizeKey w) empty) (patch empty) (tape n b) (board n empty b)
    (east n empty) (congrArg (fun i => east i empty) (sizeInput n b))
    (assembly n empty b) (west n empty b) (dark n empty b)

private theorem bounds (endAt : Word → Int) (row : Word → Row) (w : Word) :
    ((build endAt row).data w).length=(endAt w-site 0).toNat := List.length_ofFn

theorem width : ((code empty).data (tape n b)).length=(east n empty-site 0).toNat :=
  (bounds (fun w => east (sizeKey w) empty) (patch empty) (tape n b)).trans
    (congrArg (fun i => (east i empty-site 0).toNat) (sizeInput n b))

theorem uniform :
    ((code empty).data (tape n true)).length=((code empty).data (tape n false)).length :=
  (width n empty true).trans (width n empty false).symm

end Rule30.Coupler.Tide
