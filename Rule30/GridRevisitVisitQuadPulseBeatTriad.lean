import Rule30.GridRevisitVisitQuadPulseBeatTower

/-!
At tick 31 of every visit three adjacent physical cells hold the low three bits of the number of visits. On the periodic row this is also the literal residue of the simultaneously growing primary pulse count. The upper two bits of this register can be assigned in place.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Triad
open Three (East western)
open Ruler (frame)

def code (j : Nat) : Nat :=
  (if j%2=0 then 0x271de1ba4 else 0x351de1ba4) ||| ((j%8) <<< 35)
def Ready (x : Row) (j : Nat) := East x 35 ∧ Window (western x) 0 38 (code j).testBit
def flow (p : Nat) : Nat → Trace
  | 0 => []
  | t+1 => Dispatch.wire (8+(p+t)) :: flow p t
def assignHigh (x : Row) (k : Nat) : Row := fun i =>
  if i= -36 then k.testBit 1 else if i= -37 then k.testBit 2 else x i
def Displays (x : Row) (j : Nat) :=
  x (-35)=(j%8).testBit 0 ∧ x (-36)=(j%8).testBit 1 ∧ x (-37)=(j%8).testBit 2

variable {x : Row} {j k p : Nat}

theorem wave (h : East x p) (t : Nat) :
    western (frame x t)=fillTrace (flow p t) (western x) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih => rw [Three.western_next,(h.stays t).input,ih,flow];rfl

theorem code_mod (j : Nat) : code (j%8)=code j := by
  rw [code,code,Nat.mod_mod,show j%8%2=j%2 by omega]

theorem march (j : Nat) : Repeat.manyBits (flow 35 96) (code j)%2^38=code (j+1) := by
  have e : ∀i : Fin 8,Repeat.manyBits (flow 35 96) (code i.val)%2^38=code (i.val+1) := by
    decide +kernel
  have h := e ⟨j%8,by omega⟩
  rw [←code_mod (j+1),show (j+1)%8=(j%8+1)%8 by omega,code_mod,←code_mod j]
  exact h

theorem Ready.next (h : Ready x j) : Ready (frame x 96) (j+1) := by
  constructor
  · intro z l
    rw [h.1.stays _ _ l]
    unfold Three.wind Three.phaseBit
    rfl
  intro r l
  have p : Arithmetic.Agree 38 (western x) (code j).testBit :=
    fun r l => by simpa only [Nat.zero_add] using h.2 r l
  rw [Nat.zero_add,wave h.1,fillLocalMany p _ r l,Repeat.many_ok,←march,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem Ready.after (h : Ready x j) (k : Nat) : Ready (frame x (96*k)) (j+k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Ruler.origin] using h
  | succ k ih => rw [Nat.mul_succ,Ruler.add,←Nat.add_assoc];exact ih.next

theorem Ready.showing (h : Ready x j) : Displays x j := by
  have f : ∀k : Fin 8, (code k).testBit 35=k.val.testBit 0 ∧
      (code k).testBit 36=k.val.testBit 1 ∧ (code k).testBit 37=k.val.testBit 2 := by decide +kernel
  have u := f ⟨j%8,by omega⟩
  dsimp only at u
  rw [code_mod] at u
  exact ⟨(h.2 35 (by decide)).trans u.1,(h.2 36 (by decide)).trans u.2.1,
    (h.2 37 (by decide)).trans u.2.2⟩

theorem initial : Ready (frame (runFrom false) 31) 0 := by
  have h := (fixed false 0 0).1.1
  have q : Arithmetic.Agree 38 (western (runFrom false)) (word false).testBit := by
    intro j l
    rw [runFrom,panel,(installed _).2]
    by_cases p : j<36
    · exact if_pos p
    rcases (by omega : j=36 ∨ j=37) with rfl|rfl <;> rfl
  have u : Repeat.manyBits (flow 4 31) (word false)%2^38=code 0 := by decide +kernel
  refine ⟨h.stays 31,?_⟩
  intro r l
  rw [Nat.zero_add,wave h,fillLocalMany q _ r l,Repeat.many_ok,←u,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem visit (j : Nat) : Ready (frame (runFrom false) (96*j+31)) j := by
  rw [Nat.add_comm,Ruler.add]
  simpa only [Nat.zero_add] using initial.after j

theorem Ready.replace (h : Ready x j) (l : j%2=k%2) : Ready (assignHigh x k) k := by
  have e : ∀q u : Fin 8,q.val%2=u.val%2 → ∀r : Fin 38,
      (if r.val=36 then u.val.testBit 1 else if r.val=37 then u.val.testBit 2
       else (code q).testBit r.val)=(code u).testBit r.val := by decide +kernel
  constructor
  · intro z p
    rw [assignHigh,if_neg (by omega),if_neg (by omega),h.1 _ p]
  intro r p
  have d := e ⟨j%8,by omega⟩ ⟨k%8,by omega⟩ (by dsimp;omega) ⟨r,p⟩
  dsimp only at d
  have a : (k%8).testBit 1=k.testBit 1 ∧ (k%8).testBit 2=k.testBit 2 := by
    rw [show (8:Nat)=2^3 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow];simp
  rw [a.1,a.2,code_mod,code_mod] at d
  have q := h.2 r p
  simp only [western,Nat.zero_add] at q
  simp only [western,assignHigh,Nat.zero_add,
    show ((-↑r:Int)= -36)=(r=36) by apply propext;omega,
    show ((-↑r:Int)= -37)=(r=37) by apply propext;omega,q]
  exact d

theorem cell (x : Row) (k : Nat) (i : Int) (h : i≠ -36) (p : i≠ -37) :
    assignHigh x k i=x i := by rw [assignHigh,if_neg h,if_neg p]

theorem Ready.control (h : Ready x j) (l : j%2=k%2) (d : Nat) :
    Displays (frame (assignHigh x k) (96*d)) (k+d) :=
  ((h.replace l).after d).showing

theorem ordinary (j : Nat) :
    let t := 96*j+31
    Rule30.run (runFrom false) t (↑t-35)=(j%8).testBit 0 ∧
    Rule30.run (runFrom false) t (↑t-36)=(j%8).testBit 1 ∧
    Rule30.run (runFrom false) t (↑t-37)=(j%8).testBit 2 := by
  have h := (visit j).showing
  unfold Displays Ruler.frame at h
  simpa only [Int.add_comm (-35),Int.add_comm (-36),Int.add_comm (-37),Int.sub_eq_add_neg] using h

end Quad.Pulse.Beat.Toggle.Triad

end Rule30.Grid.Revisit.Visit
