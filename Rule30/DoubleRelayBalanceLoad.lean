import Rule30.DoubleRelayBalanceBase

/-!
A natural balance is loaded by an exact inverse on a blank eastern
tail. Its western head determines the value. Each forward command
takes one unit from the balance, continuing into signed surplus when
the balance passes zero.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler

def previous (x : Row) : Row := fun j => Tide.undo x 19 (j-1)
def back (x : Row) : Nat → Row
  | 0 => x
  | t+1 => previous (back x t)
def load (y : Nat) := back basis (512*y)
def remain (r y : Nat) := frame (load y) (512*r)
def edge (y : Nat) : Int := -35-1536*(y:Int)

variable {x : Row}

theorem Blank.previous (h : Blank x) : frame (Balance.previous x) 1=x := by
  funext j
  have g := congrFun (Tide.forward (r:=19) (y:=x) (fun k hk => h _ (by omega))) j
  change localRule (Tide.undo x 19 (j+1-1-1)) (Tide.undo x 19 (j+1-1))
    (Tide.undo x 19 (j+1+1-1))=x j
  rw [Int.add_sub_cancel,Int.add_sub_cancel]
  exact g

theorem Blank.back (h : Blank x) (t : Nat) : Blank (Balance.back x t) := by
  cases t
  · exact h
  intro j hj
  rw [Balance.back,Balance.previous]
  exact Tide.empty _ (by omega)

theorem Blank.recover (h : Blank x) (t s : Nat) :
    frame (Balance.back x (t+s)) t=Balance.back x s := by
  induction t with
  | zero => rw [Nat.zero_add,Ruler.origin]
  | succ t ih =>
    rw [Nat.succ_add,Balance.back,show t+1=1+t by omega,Ruler.add,(h.back _).previous,ih]

theorem Blank.restore (h : Blank x) (t : Nat) : frame (Balance.back x t) t=x := h.recover t 0

theorem previousLoad (y : Nat) : back (load y) 512=load (y+1) := by
  have g (x : Row) (k n : Nat) : back (back x k) n=back x (k+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [back,ih,Nat.add_succ,back]
  rw [load,load,g,Nat.mul_succ]

theorem decrease (y : Nat) : frame (load (y+1)) 512=load y := by
  rw [load,load,Nat.mul_succ,Nat.add_comm,upper.blank.recover]

theorem loaded (y : Nat) : Upper (load y) := by
  induction y with
  | zero => exact upper
  | succ y ih =>
    apply Upper.earlier _ (upper.blank.back _)
    change Upper (frame (load (y+1)) 512)
    rw [decrease];exact ih

theorem head (y : Nat) : Front (load y) (edge y) := by
  have g : Front (frame (load y) (512*y)) (-35) := by
    rw [load,upper.blank.restore]
    exact front
  rw [show edge y= -35-3*↑(512*y:Nat) by unfold edge;omega]
  exact g.past

theorem west (y : Nat) (j : Int) (hj : j<edge y) : load y j=ink j := by
  rw [(head y).west _ hj,ink]
  simp only [show (edge y-j)%2=1 ↔ j%2=0 by unfold edge;omega]

theorem origin (y : Nat) : remain y y=basis := upper.blank.restore (512*y)

theorem remainUpper (r y : Nat) : Upper (remain r y) := (loaded y).many r

theorem remainOld (y i : Nat) (le : i≤y) : remain i y=load (y-i) := by
  rw [remain,load,show 512*y=512*i+512*(y-i) by omega,upper.blank.recover]
  rfl

theorem lowStep (x : Row) (h : Upper x) :
    raw (frame x 512)=(raw x+1)%4 := by
  have a := h.code
  rw [pair,a.step.cycle.2.1,a.cycle.2.1,a.bits.1,a.step.bits.1]
  simp

theorem residue (r y : Nat) : (raw (remain r y)+y)%4=r%4 := by
  have p (n : Nat) : (raw (load n)+n)%4=0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have g := lowStep _ (loaded (n+1))
      rw [decrease] at g
      omega
  induction r with
  | zero => simpa [remain,Ruler.origin] using p y
  | succ r ih =>
    rw [remain,Nat.mul_succ,Ruler.add,lowStep _ ((loaded y).many r)]
    unfold remain at ih
    omega

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
