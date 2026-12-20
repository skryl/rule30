import Rule30.BobbinLogicReturnValuation
import Rule30.BobbinLogicTailTrioEnd

/-! Two live control modes suffice. The first transforms 5^k into
6^k, using an offset of 3 to keep the low digit among the available
branches. The second removes trailing zeroes from (6^k-1)/5.
Every branch in the certificate uses the existing three-way source
compiler. A finite budget is enough for any fixed bounded range. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
open HiddenTile.Ivy.Fifo (line)
open Tail Tail.Trio Tail.Trio.Branch
set_option Elab.async false

inductive Phase where
  | scale
  | strip
  deriving DecidableEq

def six : Factor.Op := ⟨⟨1,1,0⟩,3⟩
def drop : Factor.Op := ⟨⟨0,0,0⟩,3⟩
def stall : Factor.Op := ⟨⟨0,0,1⟩,1⟩

/-- Site numbers 0, 1, 2 designate low digits 3, 1, 4.
The low digit 1 never occurs in the scaling loop on these inputs. -/
def op (s : Phase) (i : Site) : Option Factor.Op :=
  match s,i.val with
  | .scale,0 => some six
  | .scale,1 => some stall
  | .scale,_ => some drop
  | .strip,0 => some drop
  | .strip,_ => none

def next (s : Phase) (i : Site) : Phase :=
  match s,i.val with
  | .scale,0 | .scale,1 => .scale
  | _,_ => .strip

def result (_ : Phase) (i : Site) : Bool := i.val==2

abbrev Run := Ends op next result

def pick (b : Bool) : Nat := if b then 1 else 3
def size (t z : Nat) (b : Bool) := 5^t*(5*z+pick b)
def count (k : Nat) := 5^k+3

theorem finish (e t z : Nat) (b : Bool) :
    Run (e+t+1) .strip (size t z b+3) b := by
  induction t with
  | zero =>
    cases b
    · rw [show size 0 z false+3=5*(z+1)+digit 1 by
        change 1*(5*z+3)+3=5*(z+1)+1
        omega]
      exact Ends.stop (D:=op) (N:=next) (T:=result) (s:=.strip) (i:=1) rfl
    rw [show size 0 z true+3=5*z+digit 2 by
      change 1*(5*z+1)+3=5*z+4
      omega]
    exact Ends.stop (D:=op) (N:=next) (T:=result) (s:=.strip) (i:=2) rfl
  | succ t ih =>
    rw [show size (t+1) z b+3=5*size t z b+digit 0 by
      unfold size
      rw [Nat.pow_succ]
      change _+3=_+3
      ac_rfl]
    apply Ends.step (D:=op) (N:=next) (T:=result) (s:=.strip) (i:=0) (o:=drop) rfl
    change Run _ .strip (1*size t z b+3) b
    rw [Nat.one_mul]
    exact ih

theorem inflate (k n d : Nat) (b : Bool) (h : Run d .scale (6^k*n+3) b) :
    Run (d+k) .scale (5^k*n+3) b := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [show 5^(k+1)*n+3=5*(5^k*n)+digit 0 by
      rw [Nat.pow_succ]
      change _+3=_+3
      ac_rfl]
    apply Ends.step (D:=op) (N:=next) (T:=result) (s:=.scale) (i:=0) (o:=six) rfl
    change Run _ .scale (6*(5^k*n)+3) b
    rw [show 6*(5^k*n)=5^k*(6*n) by ac_rfl]
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    exact ih _ h

/-- All promised inputs in the given budget use the same program.
Its required depth is k+t+2 for k=5^t*(5z+1) or k=5^t*(5z+3). -/
theorem executes {d : Nat} (t z : Nat) (b : Bool) (h : size t z b+t+2≤d) :
    Run d .scale (count (size t z b)) b := by
  let k := size t z b
  let e := d-(k+t+2)
  have p : d=e+t+1+1+k := by unfold e k; omega
  rw [p,show count k=5^k*1+3 by simp [count]]
  apply inflate
  obtain ⟨v,hv⟩ := first t (5*z+pick b)
  rw [Nat.mul_one,show 6^k+3=5*size t (z+v) b+digit 2 by
    unfold k size
    rw [hv,show digit 2=4 by rfl]
    rw [show 5*z+pick b+5*v=5*(z+v)+pick b by omega]
    omega]
  apply Ends.step (D:=op) (N:=next) (T:=result) (s:=.scale) (i:=2) (o:=drop) rfl
  change Run _ .strip (1*size t (z+v) b+3) b
  rw [Nat.one_mul]
  exact finish _ _ _ _

def program (d : Nat) := compile op next result d .scale

/-- Concrete binary-source exhaustion. The initial controller is a
function of the depth, independent of which case and which input of
that depth was chosen. -/
theorem bounded {d : Nat} (t z : Nat) (b : Bool) (h : size t z b+t+2≤d) :
    (∃u,line Bobbin.source (Trio.tape (program d) (count (size t z b))) u=[]) ↔ b=true :=
  halts (executes t z b h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
