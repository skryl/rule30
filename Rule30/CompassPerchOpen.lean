import Rule30.CompassPerchRail

/-!
An earlier test is available at the true command opening, one
head stride after a visit. The higher position signals zero or
empty. The other is guaranteed to signal on a one. This aligns
the positive marker with the exact empty launch of the compiler.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Queue (Splice launch panel)
open Queue.Tower (Tail)
open Ruler (frame)
open CTS (Program)

def opening (j : Nat) (w : Word) := launch j w+2^j
def high (p : Program) (w : Word) (i : Nat) := ray p w i
def low (p : Program) (w : Word) (i : Nat) :=
  (board p w).tap (index p w i+3)
def begin (p : Program) (w : Word) (i t : Nat) :=
  (panel p).P*(t+2^index p w i)

theorem split (j : Nat) (w : Word) :
    opening j w=2^(j+1)*(Queue.body w/2+1) := by
  have a : Queue.body w/2*2=Queue.body w := by have := Queue.twice w;omega
  rw [opening,Queue.formula,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add 2,
    Nat.mul_comm 2 (Queue.body w/2),a]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem readOdd (s : Splice) {d : Int} (a : Tail s.u d) (j n : Nat)
    (h : s.tap j+631≤d) :
    hit (s.row (2^j*n)) 0 (s.tap j) ↔ n%2=1 := by
  rw [hit_iff,Ruler.origin]
  have e : Edge (s.row (2^j*n)) d (s.tap j) (decide (n%2=1)) := by
    intro i l u
    rw [←agrees a _ (by omega),←Nat.zero_add (2^j*n)]
    by_cases b : i=s.tap j
    · subst i
      rw [s.stride,s.zero,decide_eq_true rfl,Bool.and_true]
    rw [s.periodic 0 j n i (by omega),s.zero,decide_eq_false b,Bool.and_false,Bool.xor_false]
  rw [e.exact.1,decide_eq_true_eq]

variable {p : Program} {w : Word} {i t : Nat}

theorem atOpen (h : Visit p w i t) :
    frame ((code p).row w) (begin p w i t)=
      (board p w).row (opening (index p w i) (current p w i).tape) := by
  let s := board p w
  change (panel p).after ((code p).row w) (t+_)=_
  rw [Queue.Panel.plus,opening,s.add]
  exact congrArg (fun y => (panel p).after y (2^index p w i)) (linked h).2.1

theorem upperSignal (h : Visit p w i t) :
    hit ((code p).row w) (begin p w i t) (high p w i) ↔
      (current p w i).tape.head?≠some true := by
  rw [hit_iff,atOpen h,split,Ne,←head]
  have z := readOdd (board p w) (tail p w) _ (Queue.body (current p w i).tape/2+1)
    (covered p w i)
  rw [hit_iff,Ruler.origin] at z
  rw [high,ray,beam,z,←parity,decide_eq_true_eq]
  omega

theorem lowerSignal (h : Visit p w i t)
    (e : (current p w i).tape.head?=some true) :
    hit ((code p).row w) (begin p w i t) (low p w i) := by
  let j := index p w i
  obtain ⟨v,f⟩ := List.head?_eq_some_iff.mp e
  rw [hit_iff,atOpen h,f,opening,←show Queue.skip j true=2^j by rfl,Queue.pop,Queue.formula]
  have u : (board p w).tap (j+3)+631≤base p w := by
    have b := covered p w i
    change (board p w).tap (j+1)+631≤_ at b
    have := (board p w).decreasing (by omega : j+1<j+3)
    omega
  have z := readOdd (board p w) (tail p w) (j+3) (Queue.body v+1) u
  rw [hit_iff,Ruler.origin] at z
  exact z.mpr (by have := Queue.twice v;omega)

theorem openingSignal (h : Visit p w i t) :
    (¬hit ((code p).row w) (begin p w i t) (high p w i) ∧
      hit ((code p).row w) (begin p w i t) (low p w i)) ↔
      (current p w i).tape.head?=some true := by
  rw [upperSignal h,Ne,Classical.not_not]
  exact ⟨And.left,fun e => ⟨e,lowerSignal h e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Perch
