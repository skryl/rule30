import Rule30.CouplerArchiveTrace
import Rule30.MarchSpoolAlarm
import Rule30.QuickLibrarySteerBack

/-! One common western preparation samples a stationary bit at
the first distinguishing tick without changing its trace. -/
namespace Rule30.Coupler.Archive.Socket
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open QueueVeto.FuseLine (First pulse)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option Elab.async false

variable {x y z p : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c d e f : Bool}

def program := Drive.finite [Spool.adapt false,Vault.release]

def face (x : Row) : Row := fun j=>
  if j< -13 then Drive.field program (j+13) else if j< -1 then false else x j

def reader (x : Row) (n : Nat) := repair x n (-2) (face (run x n))
def mount (p y : Row) : Row := fun j=>if j<0 then p j else y j

def Shared (x y : Row) (n : Nat) :=
  (∀j<0,x j=y j) ∧ (∀t<n,run x t (-1)=run y t (-1))

theorem self (x : Row) (n : Nat) : Shared x x n := ⟨fun _ _=>rfl,fun _ _=>rfl⟩

theorem right (j : Int) (h : -2<j) : face x j=x j :=
  by rw [face,if_neg (by omega),if_neg (by omega)]

theorem fitted (x : Row) (n : Nat) :
    run (reader x n) n=face (run x n) ∧
      ∀t≤n,∀j> (-2:Int)-↑n+↑t,run (reader x n) t j=run x t j :=
  Quick.Seven.Library.Steer.Back.restore (fun _ h=>right _ h)

theorem openEast (h : Shared x y n) (_l : t≤n) (q : -2-↑n+↑t<j) :
    run (mount (reader x n) y) t j=run y t j := by
  apply light_cone
  intro i d _
  rw [mount]
  split
  · rename_i z
    exact ((fitted x n).2 0 (by omega) i (by omega)).trans (h.1 i z)
  rfl

theorem opens (h : Shared x y n) :
    run (mount (reader x n) y) n=face (run y n) := by
  have west : ∀j<0,run (mount (reader x n) y) n j=run (reader x n) n j ∨ j= -1 := by
    intro j l
    cases n with
    | zero => exact .inl (by rw [run,run,mount,if_pos l])
    | succ n =>
      by_cases d : j= -1
      · exact .inr d
      left
      have z (i : Int) (g : i≤ -1) :
          run (mount (reader x (n+1)) y) n i=run (reader x (n+1)) n i := by
        apply retained (i:=-1) (fun u f=>by rw [mount,if_pos (by omega)]) _ i g
        intro t m
        rw [openEast h (by omega) (by omega),(fitted x (n+1)).2 _ (by omega) _ (by omega),
          h.2 _ (by omega)]
      rw [run,run,step,step,z _ (by omega),z _ (by omega),z _ (by omega)]
  funext j
  by_cases e : -2<j
  · rw [openEast h (by omega) (by omega),right j e]
  have p := (west j (by omega)).resolve_right (by omega)
  rw [p,(fitted x _).1,face,face,if_pos (by omega : j< -1),if_pos (by omega : j< -1)]

theorem raw (x : Row) :
    Vault.At (view (face x) (-13)) program 0 (Spool.bare (x (-1))) := by
  have z : station (view (face x) (-13)) 0=view (face x) (-13) := by
    funext j;simp [station,view,position,run]
  rw [Vault.At,z,show Drive.skip program 0=program by funext j;simp [Drive.skip]]
  constructor
  · intro j l
    rw [view,face,if_pos (by omega),show (-13:Int)+j+13=j by omega]
  let temp : Row := fun i=>if i=12 then x (-1) else false
  rw [Center.words_equal (y:=temp) (b:=0) (fun i l=>by
    unfold temp
    rw [view,face,if_neg (by omega)]
    split
    · rw [if_neg (by omega)]
    rw [if_pos (by omega),show (-13:Int)+(0+↑i)= -1 by omega])]
  unfold temp
  cases x (-1) <;> decide +kernel

def Dock (x : Row) (t : Nat) (b : Bool) :=
  Base (run x t) (-39) 252 ∧ word (run x t) (-39) 13=Vault.target b

theorem ship (x : Row) : Dock (face x) 52 (x (-1)) := by
  have r := Spool.ship (s:=false) (raw x) rfl rfl
  rw [Bool.xor_false] at r
  have g := Drive.exhausted (w:=[Spool.adapt false,Vault.release]) r.1
  change Base (run (view _ _) 52) (-26) 252 at g
  rw [view_run] at g
  constructor
  · intro j l
    have q := g (j+13) (by omega)
    rw [view,show (-13:Int)+(j+13)=j by omega,show j+13-(-26)=j-(-39) by omega] at q
    exact q
  rw [←r.2]
  apply Center.words_equal
  intro j _
  rw [station,view,view_run,view,show (-13:Int)+(position (0+2)+(0+↑j))= -39+↑j by
    unfold position;omega]

theorem sent (h : Shared x y n) :
    Dock (mount (reader x n) y) (n+52) (run y n (-1)) := by
  rw [Dock,run_add,opens h]
  exact ship _

end Rule30.Coupler.Archive.Socket
