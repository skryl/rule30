import Rule30.Ruler
import Rule30.RunwayAlarm
import Rule30.TritProgram

/-!
Install a prescribed left receiver alongside an arbitrary right-hand
source. The right half-line evolves exactly as it would on its own.
At a chosen time the receiver is ready, independently of the source.
-/
namespace Rule30.Capture
open Ruler

abbrev Rail := Nat → Bool

def shift (x : Row) (a : Int) : Row := fun j => x (a+j)

theorem translate (x : Row) (a : Int) (t : Nat) :
    run (shift x a) t=shift (run x t) a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [run,ih]
    simp only [shift,run,step,Int.add_assoc,Int.add_sub_assoc]

theorem moving (x : Row) (a : Int) (t : Nat) :
    frame (shift x a) t=shift (frame x t) a := by
  funext j
  simp only [frame,translate,shift,Int.add_assoc]

def glue (x : Row) (p : Rail) : Row := fun j =>
  if j<0 then p (-1-j).toNat else x j

theorem right (x : Row) (p : Rail) (t : Nat) :
    ∀ j≥0, frame (glue x p) t j=frame x t j :=
  same (fun j hj => if_neg (by omega)) t

theorem left (x : Row) (p : Rail) (i : Nat) :
    glue x p (-1-i)=p i := by simp [glue,show (-1:Int)-↑i<0 by omega,show ((-1:Int)-(-1-i)).toNat=i by omega]

def pair (x : Row) := (x 0,x 1)
def pull (p : Rail) (v : Bool × Bool) : Rail :=
  fun j => (Latched.pairs p v (j+1)).1

private theorem neighbors (x : Row) (p : Rail) (n : Nat) :
    let y := glue x (pull p (pair x))
    (y (-1-n+1),y (-1-n+2))=Latched.pairs p (pair x) n := by
  dsimp only
  match n with
  | 0 =>
    rw [show (-1:Int)-↑(0:Nat)+1=0 by decide,show (-1:Int)-↑(0:Nat)+2=1 by decide]
    rfl
  | 1 =>
    rw [show (-1:Int)-↑(1:Nat)+1= -1-↑(0:Nat) by decide,left,
      show (-1:Int)-↑(1:Nat)+2=0 by decide]
    rfl
  | n+2 =>
    rw [show (-1:Int)-↑(n+2:Nat)+1= -1-↑(n+1:Nat) by omega,left,
      show (-1:Int)-↑(n+2:Nat)+2= -1-↑n by omega,left]
    rfl

theorem one (x : Row) (p : Rail) :
    frame (glue x (pull p (pair x))) 1=glue (frame x 1) p := by
  funext j
  by_cases h : j<0
  · obtain ⟨n,rfl⟩ : ∃ n : Nat,j= -1-↑n := ⟨(-1-j).toNat,by omega⟩
    let y := glue x (pull p (pair x))
    have eq : frame y 1 (-1-n)=localRule (y (-1-n)) (y (-1-n+1)) (y (-1-n+2)) := by
      simp only [frame,run,step,Int.natCast_one,Int.add_sub_cancel,
        show (-1:Int)-n+1+1= -1-n+2 by omega]
    rw [eq,show y (-1-n)=(Latched.pairs p (pair x) (n+1)).1 from left _ _ n,
      show y (-1-n+1)=(Latched.pairs p (pair x) n).1 from congrArg Prod.fst (neighbors x p n),
      show y (-1-n+2)=(Latched.pairs p (pair x) n).2 from congrArg Prod.snd (neighbors x p n),
      left]
    change ((p n ^^ _) ^^ _)=p n
    simp [Bool.xor_assoc]
  exact (right x _ 1 j (by omega)).trans (if_neg h).symm

/-- Only earlier samples of the exposed boundary are needed. -/
def rewind (x : Row) : Nat → Rail → Rail
  | 0,p => p
  | t+1,p => rewind x t (pull p (pair (frame x t)))

theorem at_time (x : Row) (t : Nat) (p : Rail) :
    frame (glue x (rewind x t p)) t=glue (frame x t) p := by
  induction t generalizing p with
  | zero => rw [origin,origin];rfl
  | succ t ih => rw [rewind,add,ih,one,←add]

theorem prior {x y : Row} {t : Nat}
    (e : ∀ k<t, pair (frame x k)=pair (frame y k)) (p : Rail) :
    rewind x t p=rewind y t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [rewind,rewind,e _ (by omega)]
    exact ih (fun k h => e k (by omega)) _

def Tail (p : Rail) (n : Nat) := ∀ i : Nat, p (n+i)=Latched.col (296+i) 0

theorem Tail.pull {p : Rail} {n : Nat} (a : Tail p n) (v : Bool × Bool) :
    Tail (Capture.pull p v) (n+143) := by
  intro i
  rw [Capture.pull,show n+143+i+1=n+144+i by omega,Latched.track _ _ _ a i]

theorem Tail.rewind {p : Rail} {n : Nat} (a : Tail p n) (x : Row) (t : Nat) :
    Tail (Capture.rewind x t p) (n+143*t) := by
  induction t generalizing n p with
  | zero => exact a
  | succ t ih =>
    rw [Capture.rewind,show n+143*(t+1)=n+143+143*t by omega]
    exact ih (a.pull _)

end Rule30.Capture
