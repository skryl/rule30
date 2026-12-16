import Rule30.CouplerFresh
import Rule30.CouplerArchiveCross

/-! Supply any downstream program to a shared pair of raw traces. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

def mesh (p y : Row) : Row := fun j=>if j< -1 then p j else y j
def cable (p x : Row) (n : Nat) := repair x n (-2) (mesh p (run x n))

theorem right (j : Int) (h : -2<j) : mesh p x j=x j :=
  by rw [mesh,if_neg (by omega)]

theorem fitted (p x : Row) (n : Nat) :
    run (cable p x n) n=mesh p (run x n) ∧
      ∀t≤n,∀j> (-2:Int)-↑n+↑t,run (cable p x n) t j=run x t j :=
  Quick.Seven.Library.Steer.Back.restore (fun _ h=>right _ h)

theorem openEast (h : Shared x y n) (_l : t≤n) (q : -2-↑n+↑t<j) :
    run (mount (cable p x n) y) t j=run y t j := by
  apply light_cone
  intro i d _
  rw [mount]
  split
  · rename_i z
    exact ((fitted p x n).2 0 (by omega) i (by omega)).trans (h.1 i z)
  rfl

theorem opens (h : Shared x y n) :
    run (mount (cable p x n) y) n=mesh p (run y n) := by
  have west : ∀j<0,run (mount (cable p x n) y) n j=run (cable p x n) n j ∨ j= -1 := by
    intro j l
    cases n with
    | zero => exact .inl (by rw [run,run,mount,if_pos l])
    | succ n =>
      by_cases d : j= -1
      · exact .inr d
      left
      have z (i : Int) (g : i≤ -1) :
          run (mount (cable p x (n+1)) y) n i=run (cable p x (n+1)) n i := by
        apply retained (i:=-1) (fun u f=>by rw [mount,if_pos (by omega)]) _ i g
        intro t m
        rw [openEast (p:=p) h (by omega) (by omega),(fitted p x (n+1)).2 _ (by omega) _ (by omega),
          h.2 _ (by omega)]
      rw [run,run,step,step,z _ (by omega),z _ (by omega),z _ (by omega)]
  funext j
  by_cases e : -2<j
  · rw [openEast (p:=p) h (by omega) (by omega),right j e]
  have pick := (west j (by omega)).resolve_right (by omega)
  rw [pick,(fitted p x _).1,mesh,mesh,if_pos (by omega : j< -1),if_pos (by omega : j< -1)]


def face (c d : Bool) (p : Row) : Row := fun j=>
  if j< -21 then route (passes 3) p (j+21) else (pad c d).testBit (j+21).toNat

def reader (c d : Bool) (p x : Row) (t : Nat) := cable (face c d p) x t

theorem receive (c d : Bool) (x p : Row) :
    let z := view (mesh (face c d p) x) (-21)
    West z (route (passes 3) p) ∧ Has z (token c d (x (-1))) := by
  dsimp only
  constructor
  · intro j l
    rw [view,mesh,if_pos (by omega),face,if_pos (by omega),show (-21:Int)+j+21=j by omega]
  change word _ 0 21=pad c d+2^20*(x (-1)).toNat
  rw [show 21=20+1 by decide,MovingReel.March.joined,
    Center.words_equal (y:=fun j=>(pad c d).testBit j.toNat) (b:=0) (n:=20)
      (fun i _=>by rw [view,mesh,if_pos (by omega),face,if_neg (by omega),
        show (-21:Int)+(0+↑i)+21=0+↑i by omega])]
  have r : word (fun j=>(pad c d).testBit j.toNat) 0 20=pad c d := by
    cases c <;> cases d <;> decide +kernel
  rw [r]
  rfl

theorem reached (h : Shared x y t) :
    let z := view (run (mount (reader c d p x t) y) t) (-21)
    West z (route (passes 3) p) ∧ Has z (token c d (run y t (-1))) := by
  dsimp only
  rw [reader,opens h]
  exact receive ..

theorem rewrite (h : Shared x y t) :
    let z := view (run (mount (reader c d p x t) y) (t+78)) (-60)
    West z p ∧ Has z (live (first c d (run y t (-1))) (second c d)) := by
  have r := reached (c:=c) (d:=d) (p:=p) h
  have e (z : Row) : view (run z (t+78)) (-60)=station (view (run z t) (-21)) 3 := by
    funext j
    rw [station,view,view,view_run,view,←run_add]
    congr 1
    unfold position
    omega
  dsimp only
  rw [e]
  exact next r.2 r.1

end Rule30.Coupler.Fresh
