import Rule30.LampStopSpool
import Rule30.TrackSpoolCrossOrbit

/-!
Preserve the entire useful ribbon, through every age. Put the tap in
a final constant true lane after all useful letters. The west uses
the same period-533 field and the east the same period-five stock,
independently of the length, letter values and return order.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
set_option Elab.async false
set_option maxHeartbeats 2500000

def order (r : Nat) (bs : Word) := pitch r * (bs.length+1)
def edge (r d : Nat) (bs : Word) : Int :=
  ray (time d)+↑(pitch r*bs.length)+↑(jump r)+34

def template (r d : Nat) (bs : Word) : Row := fun i =>
  let z := edge r d bs
  if z<i then TrackSpool.Pulse.base z i else
    (ribbon r (bs++[true]))[(z-i).toNat]?.getD false

def board (r d : Nat) (bs : Word) := mount (time d) (template r d bs)
def east : Period := ⟨[false,false,true,true,true],by decide⟩
def width (r d : Nat) (bs : Word) := (edge r d bs).toNat
def code (r extra : Nat) : Encoding where
  left := Canal.wall
  right := east
  start _ := 1
  data bs :=
    let d := order r bs+extra
    List.ofFn fun i : Fin (width r d bs) => board r d bs (1+↑i.val)

variable {r d : Nat} {bs : Word} {i : Int}

theorem tap (r d : Nat) (bs : Word) :
    start (edge r d bs-↑(pitch r*bs.length)) r-34=ray (time d) := by
  unfold start edge
  omega

theorem original (r d : Nat) (bs : Word) :
    TrackSpool.Front.East (template r d bs) (edge r d bs) ∧
    Fits (template r d bs) (edge r d bs) r (bs++[true]) := by
  refine ⟨fun i h => by rw [template,if_pos h],?_⟩
  apply see
  intro j l
  rw [raw,run,Int.natCast_zero,Int.add_zero,template,if_neg (by omega),
      show (edge r d bs-(edge r d bs-↑j)).toNat=j by omega,
      List.getElem?_eq_getElem l]
  rfl

theorem eastEdge (r d : Nat) (bs : Word) :
    TrackSpool.Front.East (board r d bs) (edge r d bs) := by
  intro i h
  rw [board,above _ _ (by unfold edge at h;omega)]
  exact (original _ _ _).1 i h

theorem laneSample (r d : Nat) (bs : Word) (s : Nat)
    (l : edge r d bs-↑(pitch r*bs.length)≤i) :
    raw (board r d bs) s i=raw (template r d bs) s i :=
  intact _ _ _ (by unfold edge at l;omega)

theorem useful (r d : Nat) (bs : Word) :
    Fits (board r d bs) (edge r d bs) r bs := by
  apply see
  intro j l
  have m := measure r bs
  rw [laneSample r d bs _ (by omega),raw,run,Int.natCast_zero,Int.add_zero,
    template,if_neg (by omega),show (edge r d bs-(edge r d bs-↑j)).toNat=j by omega]
  rw [show ribbon r (bs++[true])=ribbon r bs++ribbon r [true] by
    rw [ribbon,List.flatMap_append];rfl,List.getElem?_append_left l,
    List.getElem?_eq_getElem l]
  rfl

/-- All earlier table rows and later returns of all useful lanes
remain available on this very same oscillator run. -/
theorem active (r d : Nat) (bs : Word) (l : order r bs≤d) :
    Live (board r d bs) (time d) (edge r d bs) true r bs := by
  rw [order,Nat.mul_succ] at l
  exact activate (eastEdge _ _ _) (useful _ _ _) (by omega)

private theorem period (n : Nat) : east.read n=decide ((-↑n-1:Int)%5<3) := by
  have g : ∀ j : Fin 5,east.read j.val=decide ((-↑j.val-1:Int)%5<3) := by decide
  have q := g ⟨n%5,by omega⟩
  dsimp only at q
  rw [show east.read n=east.read (n%5) by
    simp [east,Period.read],q]
  apply decide_eq_decide.mpr
  omega

theorem sized (r d : Nat) (bs : Word) :
    ↑(width r d bs)=edge r d bs := by
  rw [width,Int.toNat_of_nonneg]
  unfold edge
  rw [location]
  omega

theorem installed (r extra : Nat) (bs : Word) :
    (code r extra).row bs=board r (order r bs+extra) bs := by
  let d := order r bs+extra
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i<1
  · rw [if_pos h,Canal.wall_read]
    have g := left (template r d bs) (time d) (1-i-1).toNat
    rwa [show (0:Int)-↑(1-i-1).toNat=i by omega,eq_comm] at g
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  rename_i u
  rw [List.length_ofFn] at u ⊢
  have w := sized r (order r bs+extra) bs
  rw [period,eastEdge _ _ _ i (by omega),TrackSpool.Pulse.base]
  apply decide_eq_decide.mpr
  omega

end Rule30.LampStop.Spool
