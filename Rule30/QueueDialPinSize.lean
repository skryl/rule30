import Rule30.QueueDialPinResult
import Rule30.CompassQueueFastTape

/-! The receiver can recover the initial size from the westernmost one. Only this scale is needed to start. The seed is finite and injective. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def edge (x : Row) (a : Nat) :=
  x (-2*↑a)=true ∧ ∀i : Int,i< -2*(a:Int) → x i=false

def size (x : Row) (k : Nat) :=
  ∃a,edge x a ∧ a<2^(3*k) ∧ ∀i<k,2^(3*i)≤a

theorem bounds (w : Word) :
    edge (seed w) (body w) ∧ seed w 0=true ∧ ∀i>0,seed w i=false := by
  refine ⟨west _,?_,fun i h => stored w i (Or.inr h)⟩
  rw [seed,east _ 0 (by omega)];rfl

theorem uniqueEdge {x : Row} {a b : Nat} (f : edge x a) (g : edge x b) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have z := f.2 _ (show -2*(b:Int)< -2*(a:Int) by omega)
    rw [g.1] at z;contradiction
  · exact h
  have z := g.2 _ (show -2*(a:Int)< -2*(b:Int) by omega)
  rw [f.1] at z;contradiction

theorem injective {u v : Word} (e : seed u=seed v) : u=v := by
  have f := (bounds u).1
  rw [e] at f
  apply Fast.tape
  rw [uniqueEdge f (bounds v).1,Nat.mod_eq_of_lt]
  have h := bounded v
  rw [Nat.pow_add]
  omega

theorem width (w : Word) (k : Nat) : body w<2^(3*k) ↔ w.length≤k := by
  induction w generalizing k with
  | nil =>
    exact iff_of_true (Nat.two_pow_pos _) (Nat.zero_le _)
  | cons b w ih =>
    cases k with
    | zero =>
      rw [body,List.length_cons]
      simp
    | succ k =>
      rw [List.length_cons,Nat.succ_le_succ_iff,←ih,body,
        show 3*(k+1)=3*k+3 by omega,Nat.pow_add]
      cases b <;> simp [Bool.toNat] <;> omega

theorem known (w : Word) (k : Nat) : size (seed w) k ↔ k=w.length := by
  constructor
  · rintro ⟨a,h,f,g⟩
    obtain rfl := uniqueEdge h (bounds w).1
    have q := (width w k).mp f
    exact Nat.le_antisymm (Nat.le_of_not_gt fun y => Nat.not_le_of_lt (bounded w) (g _ y)) q
  rintro rfl
  exact ⟨_,(bounds w).1,bounded w,
    fun i l => Nat.le_of_not_gt fun z => Nat.not_le_of_lt l ((width w i).mp z)⟩

def stops (p : CTS.Program) (x : Row) :=
  ∃k,size x k ∧ ∃t,event p x k t

theorem actual (p : CTS.Program) (w : Word) : stops p (seed w) ↔ halts p w := by
  simp only [stops,known,exists_eq_left,halts]

theorem compiled (p : Two.CM.Table) (s : Two.CM.State) :
    stops Penta.Fixed.source (seed (Penta.CM.input p s)) ↔ Two.CM.Terminates p s :=
  (actual ..).trans (fixed p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
