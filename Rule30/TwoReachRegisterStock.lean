import Rule30.TwoReachRegisterStream
import Rule30.PulseCycle

/-!
Exact finite preparations and periodic stock for the carried
register. The controller never uses a future register value.
-/
namespace Rule30.Two.Reach.Register
open Feedback.Control
open Routing.Op (Pins)
open Rotor.Front.Pulse (half_period eventuallyRepeats)

def patch (p : Program) (s : Reg) (n : Nat) : Row := fun j =>
  if j< -(19*(turns p n:Int)) then false else
  if j<0 then prefixRow p 0 n j else input p s j

variable {p : Program} {s : Reg} {i n : Nat}

theorem span (p : Program) (i n : Nat) :
    Pins (supply p i) (19*(turns p (i+n)-turns p i)) (prefixRow p i n) := by
  induction n generalizing i with
  | zero => rw [Nat.add_zero];intro j lo hi;omega
  | succ n ih =>
    intro j lo hi
    rw [next p i j hi,prefixRow]
    have a := Dense.pins (p i).device.safe (ih (i+1))
    have e : (p i).device.tape.length=(p i).length := (p i).cost
    exact a _ (by rw [e,show i+1+n=i+(n+1) by omega,
      show turns p (i+1)=turns p i+(p i).length by rfl];omega) hi

theorem kept (p : Program) (s : Reg) (n : Nat) (i : Int)
    (hi : -(19*(turns p n:Int))≤i) : patch p s n i=input p s i := by
  rw [patch,if_neg (by omega)]
  split
  next l =>
    rw [input,if_pos l]
    have h := span p 0 n
    rw [Nat.zero_add,show turns p 0=0 by rfl,Nat.sub_zero] at h
    exact (h i (by omega) l).symm
  rfl

theorem exterior (p : Program) (s : Reg) (n : Nat) (i : Int)
    (h : i< -(19*(turns p n:Int)) ∨ 8≤i) : patch p s n i=false := by
  rw [patch]
  split
  · rfl
  rw [if_neg (by omega),input,if_neg (by omega),if_neg (by omega)]

theorem increasing (p : Program) (h : i≤n) : turns p i+(n-i)≤turns p n := by
  induction n with
  | zero => rw [show i=0 by omega];omega
  | succ n ih =>
    by_cases a : i=n+1
    · rw [a];omega
    specialize ih (by omega)
    rw [turns];unfold Instruction.length;omega

theorem actual (p : Program) (s : Reg) (h : i≤n) (j : Int) (l : 0≤j) :
    run (patch p s n) (tick p i) (origin p i+j)=cell p s i j := by
  have g := increasing p h
  apply light_cone
  intro k lo hi
  exact kept p s n k (by unfold origin tick at lo;omega)

theorem independent (p : Program) (q s : Reg) (j : Int) (l : j<0 ∨ 8≤j) :
    input p q j=input p s j := by
  rcases l with a|a
  · simp [input,a]
  simp [input,show ¬j<0 by omega,show ¬j<8 by omega]

theorem repeats (p : Program) (i k : Nat)
    (h : ∀ j, i≤j → (p (j+k)).device.tape=(p j).device.tape) :
    supply p (i+k)=supply p i := by
  have eq (j : Nat) (l : i≤j) (n : Nat) :
      prefixRow p (j+k) n=prefixRow p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [prefixRow,prefixRow,h _ l,show j+k+1=j+1+k by omega,ih _ (by omega)]
  funext r
  exact congrFun (eq i (Nat.le_refl _) _) r

theorem periodic (p : Program) (s : Reg) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → (p (j+k)).device.tape=(p j).device.tape) :
    eventuallyRepeats (input p s) := by
  have long := increasing p (show i≤i+k by omega)
  apply half_period (tick p (i+k)) (tick p i)
    (19*(turns p (i+k)-turns p i)) (-19*turns p (i+k)) (by omega)
  intro j lo
  let r := j+19*turns p (i+k)
  have neg : r<0 := by unfold r;omega
  have a := (steps p s (i+k)).base r neg
  have b := (steps p s i).base r neg
  rw [repeats p i k h] at a
  rw [Recurrent.frame] at a b
  rw [Ruler.frame,Ruler.frame,tick,tick,show j+↑(13*turns p (i+k):Nat)=
      r-6*turns p (i+k) by unfold r;omega,
    show j+↑(19*(turns p (i+k)-turns p i):Nat)+↑(13*turns p i:Nat)=
      r-6*turns p i by unfold r;omega,a,b]

end Rule30.Two.Reach.Register
