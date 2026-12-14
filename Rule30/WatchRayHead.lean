import Rule30.WatchVaultRay
import Rule30.WatchRayLoad

/-!
Move a control cut to the right by one cell per tick. Matching
effective symbols at the frontier mean that a single left patch
works for both words. The continuation after the scan is arbitrary.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open Diagonal.Packets.Ground renaming right → ray

def hop (x : Nat) := x ^^^ (x >>> 1 ||| x >>> 2)

def walk (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => hop (walk x n)

def letter (x : Nat) := (x.testBit 0,x.testBit 0 || x.testBit 1)
def readout (x n : Nat) := letter (walk x n)

theorem hop_bit (x i : Nat) : (hop x).testBit i =
    localRule (x.testBit i) (x.testBit (i+1)) (x.testBit (i+2)) := by
  rw [hop,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm 1 i,Nat.add_comm 2 i]
  rfl

theorem above (p : Rail) (x n i : Nat) :
    ray (build p x) n (1+↑i)=(walk x n).testBit i := by
  induction n generalizing i with
  | zero => rw [ray,run,Int.natCast_zero,Int.add_zero,Control.right,walk]
  | succ n ih =>
    rw [Diagonal.Packets.Ground.step,show (1:Int)+↑i+1=1+↑(i+1:Nat) by omega,
      show (1:Int)+↑i+2=1+↑(i+2:Nat) by omega,ih,ih,ih,walk,hop_bit]

theorem read (p : Rail) (x n : Nat) : key (build p x) n=readout x n := by
  rw [key,show ray (build p x) n 1=(walk x n).testBit 0 from above p x n 0,
    show ray (build p x) n 2=(walk x n).testBit 1 from above p x n 1]
  rfl

def slide (p : Rail) (x : Nat) : Rail :=
  fun i => (pairs p (x.testBit 0,x.testBit 1) (i+1)).1

theorem slide_eq {x y : Nat} (h : letter x=letter y) (p : Rail) :
    slide p x=slide p y := by
  have e (i : Nat) : pairs p (x.testBit 0,x.testBit 1) (i+1)=
      pairs p (y.testBit 0,y.testBit 1) (i+1) := by
    induction i with
    | zero =>
      exact congrArg (fun v : Bool × Bool => (p 0 ^^ v.2,v.1)) h
    | succ i ih => exact congrArg (push (p (i+1))) ih
  funext i
  exact congrArg Prod.fst (e i)

private theorem undo (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem advance (p : Rail) (x : Nat) :
    ray (build (slide p x) x) 1=build p (hop x) := by
  funext j
  by_cases le : j≤0
  · obtain ⟨i,rfl⟩ : ∃ i : Nat,j= -↑i := ⟨(-j).toNat,by omega⟩
    rw [ray,show (1:Nat)=0+1 by rfl,run,run,Rule30.step,Control.left,
      show -↑i+↑(0+1:Nat)-1= -↑i by omega,Control.left]
    cases i with
    | zero =>
      rw [show -↑(0:Nat)+↑(0+1:Nat)=(1:Int) by decide,Control.edge,
        show (1:Int)+1=1+↑(1:Nat) by decide,Control.right]
      exact undo _ _ _
    | succ i =>
      rw [show -↑(i+1:Nat)+↑(0+1:Nat)= -↑i by omega,Control.left]
      cases i with
      | zero =>
        rw [show -↑(0:Nat)+(1:Int)=1 by decide,Control.edge]
        exact undo _ _ _
      | succ i =>
        rw [show -↑(i+1:Nat)+(1:Int)= -↑i by omega,Control.left]
        exact undo _ _ _
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [above,Control.right,walk,walk]

def wire (x : Nat) : Nat → Rail → Rail
  | 0,p => p
  | n+1,p => wire x n (slide p (walk x n))

theorem across (x n : Nat) (p : Rail) :
    ray (build (wire x n p) x) n=build p (walk x n) := by
  induction n generalizing p with
  | zero => funext i;simp [ray,run,wire,walk]
  | succ n ih =>
    rw [wire,Diagonal.Packets.Ground.add,ih,advance,walk]

theorem common {x y n : Nat} (h : ∀ u<n, readout x u=readout y u) (p : Rail) :
    wire x n p=wire y n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [wire,wire,slide_eq (h n (by omega))]
    exact ih (fun _ e => h _ (by omega)) _

end Rule30.Watched.Control.Motion.Vault.Ray
