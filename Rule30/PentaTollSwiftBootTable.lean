import Rule30.PentaTollSwiftBootPeriod
import Rule30.PentaTollSwiftHoldFirst

/-! Force every initial group through the last guaranteed blank.
Thereafter protect all but the statically reachable return groups.
This leaves a purely periodic menu independent of the source word. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def listen (g : Nat) :=
  !Nine.fixed.fromEast (3*g+2) && (List.range 3).any (fun r => Prune.accept (3*g+r))

def echo : Menu := fun g => if listen g then none else some false
def delay (w : List Token) := 3*(Nine.fixed.period*w.length)
def cutoff (w : List Token) := Nine.fixed.period/3+delay w
def width (w : List Token) := Nine.fixed.period+3*delay w
def menu (w : List Token) : Menu := fun g =>
  if g<cutoff w then some (Nine.fixed.startBit w g) else echo g

theorem listens (g : Nat) :
    listen g=true ↔ Nine.fixed.fromEast (3*g+2)=false ∧ ∃r,r<3 ∧ Prune.accept (3*g+r)=true := by
  simp [listen]

theorem shift (g : Nat) : listen (g+Nine.fixed.period/3)=listen g := by
  have b (r : Nat) : 3*(g+Nine.fixed.period/3)+r=3*g+r+Nine.fixed.period := by
    have := Nine.fixed.aligned
    omega
  rw [listen,listen,(schedule g).1]
  simp only [b,Prune.accept,Reach.same]

theorem repeats (i g : Nat) : echo (g+Nine.fixed.period/3*i)=echo g := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,echo,shift,←echo]
    exact ih

theorem span (w : List Token) : width w=3*cutoff w := by
  have := Nine.fixed.aligned
  unfold width cutoff
  omega

theorem scaled (w : List Token) : width w=Nine.fixed.period*(1+9*w.length) := by
  rw [width,delay,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc _ 9]
  rw [Nat.mul_comm Nine.fixed.period 9,Nat.mul_assoc]
  omega

theorem tail (w : List Token) (g : Nat) : menu w (g+cutoff w)=echo g := by
  have h : cutoff w=Nine.fixed.period/3*(1+9*w.length) := by
    have b := (span w).symm.trans (scaled w)
    have a : 3*(Nine.fixed.period/3)=Nine.fixed.period := by
      have := Nine.fixed.aligned
      omega
    have e := congrArg (fun t => t*(1+9*w.length)) a
    simp only [Nat.mul_assoc] at e
    omega
  rw [menu,if_neg (by omega),h,repeats]

def western := supply cards echo 0

theorem returned (w : List Token) (n : Nat) :
    supply cards (menu w) (width w+Nine.fixed.period*n)=western := by
  have u := Nine.fixed.aligned
  let r := width w+Nine.fixed.period*n
  have k : r=Nine.fixed.period*(1+9*w.length+n) := by rw [Nat.mul_add _ _ n,←scaled]
  have q : r=3*(cutoff w+Nine.fixed.period/3*n) := by
    rw [Nat.mul_add,←span,←Nat.mul_assoc,show 3*(Nine.fixed.period/3)=Nine.fixed.period by omega]
  change supply cards (menu w) r=supply cards echo 0
  apply sameSupply (by omega)
  · intro i
    have a (j : Nat) : cards (i+Nine.fixed.period*j)=cards i := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic.2.2,ih]
    rw [k,Nat.add_comm _ i,Nat.zero_add,a]
  intro i
  rw [show (r+i)/3=i/3+Nine.fixed.period/3*n+cutoff w by omega,tail,repeats,Nat.zero_add]

theorem fixed (w : List Token) : Fixed cards (menu w) (width w) Nine.fixed.period := by
  have a := returned w 0
  have b := returned w 1
  rw [Nat.mul_zero,Nat.add_zero] at a
  rw [Nat.mul_one] at b
  exact ⟨Nine.fixed.pos,b.trans a.symm⟩

def stock (w : List Token) := code cards (menu w) (width w) Nine.fixed.period
def board (w : List Token) := (stock w).row []

theorem loaded (w : List Token) : Fits (board w) cards (menu w) := (fixed w).ready

theorem east (w : List Token) (i : Int) (l : 8≤i) : board w i=false := by
  rw [board,stock,(fixed w).built,row,if_neg (by omega),if_neg (by omega)]

theorem common (w : List Token) (n : Nat) (i : Int) (l : i<0) :
    run (board w) (length*(width w+Nine.fixed.period*n)) i=western i := by
  have a := ((loaded w).live (width w+Nine.fixed.period*n)).base i l
  rwa [returned] at a

end Rule30.Penta.Toll.Swift.Hold.Boot
