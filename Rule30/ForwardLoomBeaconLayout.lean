import Rule30.ForwardLoomBeaconBoard

/-! A slot number determines both the clock epoch and the
available interval. Each of the three entries is written without
inspecting any other entry. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (lay Lower)
open Canal.Compare (base origin intact)
open HiddenTile.Fir (view)
open Watched.Control.Seven.Edge.Sound.Port (West ordinaryWall)
open Quick.Seven.Library.Steer.Back (repair restore)

def epoch (n : Nat) := 104*n
def index : Nat → Nat
  | 0 => 1
  | n+1 => index n+3+9*n

def cut (n : Nat) := origin (index n)
def depth (n : Nat) := index n+2+8*n
def site (n : Nat) := origin (depth n)

def emptyRow : Row := fun _ => false

def patch (n : Nat) : Job → Row
  | none => base
  | some v => repair emptyRow (epoch n) (site n+50) (board (site n) v)

def installed (n : Nat) : Job → Row
  | none => base
  | some v => board (site n) v

variable {m n : Nat} {x y : Row} {i : Int} {s : Job}

theorem distance (n : Nat) :
    site n=cut n+1066+4264*↑n ∧ cut (n+1)=site n+533+533*↑n := by
  unfold site cut depth origin
  rw [show index (n+1)=index n+3+9*n from rfl]
  omega

theorem room (n : Nat) : ↑(epoch n)+533≤cut n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l,u⟩ := distance n
    unfold epoch at *
    omega

theorem monotone (l : m≤n) : cut m≤cut n := by
  induction n with
  | zero => rw [show m=0 by omega];exact Int.le_refl _
  | succ n ih =>
    by_cases a : m=n+1
    · rw [a];exact Int.le_refl _
    have q := ih (by omega)
    obtain ⟨r,h⟩ := distance n
    omega

theorem cadence (n : Nat) : run base (epoch n)=base := by
  have a : ∀m,run base (13*m)=base := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 13*(m+1)=13+13*m by omega,run_add,ordinaryWall.2.2,ih]
  rw [show epoch n=13*(8*n) by unfold epoch;omega,a]

theorem returnTo (n : Nat) (s : Job) : run (patch n s) (epoch n)=installed n s := by
  cases s with
  | none => exact cadence n
  | some v =>
    have a : ∀ t,run emptyRow t=emptyRow := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [run,ih];rfl
    apply (restore (x:=emptyRow) (r:=site n+50) (t:=epoch n) (y:=board (site n) v) _).1
    intro i hi
    rw [a]
    exact boardTop _ _ _ hi

theorem retreat (h : Lower x i 0) (k : Nat) : Lower x (i-41*↑k) k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show i-41*↑(k+1:Nat)=i-41*↑k-41 by omega]
    exact ih.west

theorem stock (n : Nat) (s : Job) : West base (patch n s) (cut n) := by
  cases s with
  | none => exact fun _ _ => rfl
  | some v =>
    have a : Lower (run (patch n (some v)) (epoch n)) (site n-533) 0 := by
      rw [returnTo]
      exact Canal.lower _ _ _
    have r := (Canal.Latch.west (retreat a 8)).west.west.west.west.west
    have e := (distance n).1
    rw [show site n-533-41*↑(8:Nat)-41*↑(epoch n)-41-41-41-41-41=cut n by unfold epoch;omega] at r
    intro j hj
    obtain ⟨k,rfl⟩ : ∃k : Nat,j=cut n-↑k := ⟨(cut n-j).toNat,by omega⟩
    exact (intact (index n) k).trans ((r.phase (u:=0) (by decide)) k).symm

theorem ready (n : Nat) (s : Job) : Window (view (installed n s) (site n+7)) s := by
  cases s with
  | some v => exact boardWindow _ v
  | none =>
    intro j _ l
    rw [installed,view,base,image,Nat.testBit_shiftRight,show
      ((site n+7+(0+↑j)-1)%533).toNat=6+j by unfold site origin;omega]

end Rule30.ForwardLoom.Beacon
