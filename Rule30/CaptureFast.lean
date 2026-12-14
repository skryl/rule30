import Rule30.CapturePair
import Rule30.CaptureFormat

/-!
A five-site witness source whose new pair appears every tick.
Attach the same stationary readout as for the large synchronized
program. This small specialization also allows direct replay of the
entire detector cone.
-/
namespace Rule30.Capture.Fast
open Ruler Ruler.Tapped.Flow

def seed : Row := fun i => decide (i=4)
def a (t : Nat) := frame seed t 3
def b (t : Nat) := frame seed t 1
def d (t : Nat) := frame seed t 0

private theorem step (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=(frame x t i ^^ (frame x t (i+1) || frame x t (i+2))) := by
  rw [add]
  simp only [frame,run,Rule30.step,localRule]
  congr 3 <;> omega

theorem stable (t : Nat) (i : Int) (lo : 4≤i) : frame seed t i=seed i := by
  induction t with
  | zero => rw [origin]
  | succ t ih =>
    have z : frame seed t (i+1)=false ∧ frame seed t (i+2)=false := by
      have all : ∀ j>4, frame seed t j=false := by
        clear ih
        induction t with
        | zero => intro j hi;rw [origin,seed];simp [show j≠4 by omega]
        | succ t h =>
          intro j hi
          rw [step,h j hi,h _ (by omega),h _ (by omega)]
          rfl
      exact ⟨all _ (by omega),all _ (by omega)⟩
    rw [step,ih,z.1,z.2];simp

theorem next (t : Nat) : a (t+1)= !a t ∧
    b (t+1)=(b t ^^ a t) ∧ d (t+1)=(d t ^^ (b t || a t)) := by
  have fixed (k : Nat) : frame seed k 4=true := stable k _ (by decide)
  have duplicate (k : Nat) : frame seed k 2=frame seed k 3 := by
    induction k with
    | zero => rw [origin];rfl
    | succ k ih =>
      rw [step,step,ih,show (3:Int)+1=4 by decide,show (2:Int)+2=4 by decide,fixed]
      simp
  have left : a (t+1)= !a t := by
    rw [a,a,step,show (3:Int)+1=4 by decide,fixed];simp
  refine ⟨left,?_,?_⟩
  · rw [b,b,a,step,show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,duplicate];simp
  rw [d,d,b,a,step,show (0:Int)+2=2 by decide,duplicate];rfl

theorem flip_b (t : Nat) : b (t+2)= !b t := by
  rw [show t+2=t+1+1 by omega,(next _).2.1,(next _).2.1,(next _).1]
  cases a t <;> cases b t <;> rfl

theorem flip_d (t : Nat) : d (t+4)= !d t := by
  have e (k : Nat) : d (k+2)=
      (d k ^^ (b k || a k) ^^ ((b k ^^ a k) || !a k)) := by
    rw [show k+2=k+1+1 by omega,(next _).2.2,(next _).2.2,(next _).2.1,(next _).1]
  have h : a (t+2)=a t := by
    rw [show t+2=t+1+1 by omega,(next _).1,(next _).1,Bool.not_not]
  rw [show t+4=t+2+2 by omega,e,e,h,flip_b]
  cases d t <;> cases b t <;> cases a t <;> rfl

def digits (m i : Nat) :=
  if i=0 then a m else if i=1 then b m else if i=2 then d m else raw m i

theorem digital : Digital digits := by
  intro i k
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ (i≠0 ∧ i≠1 ∧ i≠2) by omega) with rfl|rfl|rfl|v
  · exact (next k).1
  · exact flip_b k
  · exact flip_d k
  simp [digits,v,literal i k]

structure Test where
  one : Bool
  two : Bool
  first : Nat
  count : Nat
  loops : Nat

namespace Test
variable (z : Test)

def start := Pair.load digits digits z.one z.two z.first z.count
def lag := Pair.lag digits digits z.one z.two
def cutoff := z.lag+z.count+8*z.loops
def stream := frame seed z.start
def row := install z.stream z.cutoff true
def reports := time z.cutoff true
def cell (t i : Nat) := run z.row t (axis z.cutoff true+↑t+↑i)
def matchesAt (t : Nat) := z.cell t 3=z.one ∧ z.cell t 1=z.two

theorem actual (t i : Nat) : z.cell t i=frame seed (z.start+t) i := by
  rw [cell,row,source _ _ _ _ _ (by omega),stream,← add]

theorem pair (t : Nat) :
    z.cell t 3=a (z.first+t) ∧ z.cell t 1=b (z.first+t) := by
  rw [z.actual,z.actual]
  have v := Pair.unchanged digits digits z.one z.two digital z.first z.count t
  exact ⟨v 0 (by decide),v 1 (by decide)⟩

theorem comparison (t : Nat) :
    z.cell (t+z.lag+1) 0 = z.cell (t+z.lag) 0 ↔ z.matchesAt t := by
  have e := Pair.gate digits digits z.one z.two digital digital (z.start+t)
  have zero : Pair.bias digits=true := by decide +kernel
  rw [Pair.delta,zero,show z.start+t+Pair.lag digits digits z.one z.two=
    z.start+(t+z.lag) by rw [lag,Nat.add_assoc],Nat.add_assoc z.start (t+z.lag)] at e
  rw [matchesAt,z.actual,z.actual,z.actual,z.actual]
  exact (show ∀ u v r : Bool, (u ^^ v)=(true ^^ r) → (v=u ↔ r=true) by decide)
    _ _ _ e |>.trans decide_eq_true_iff

theorem capture (le : z.count≤4) (t : Nat) :
    TritLatch.pulse.fires (run z.row t) ↔
      z.reports≤t ∧ (t-z.reports)%17=0 ∧ ∃ m<z.count, z.matchesAt m := by
  rw [row,fires,stream,← add,cutoff,←Nat.add_assoc z.start,←Nat.add_assoc z.start]
  have p := Pair.detector digits digits z.one z.two digital digital z.first z.count le
  have h := digital.stable (by decide : 2<3) (z.start+z.lag+z.count) z.loops
  change frame seed (z.start+z.lag+z.count+8*z.loops) 0=
    digits (z.start+z.lag+z.count) 2 at h
  rw [h,show z.start+z.lag+z.count=Pair.load digits digits z.one z.two z.first z.count+
    Pair.lag digits digits z.one z.two+z.count by rfl,p]
  simp only [reports,cutoff,Pair.Found,Pair.Hit,matchesAt,(z.pair _).1,(z.pair _).2]
  rfl

end Test
end Rule30.Capture.Fast
