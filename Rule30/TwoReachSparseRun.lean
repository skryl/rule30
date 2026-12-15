import Rule30.TwoReachSparse
import Rule30.TwoReachDwellTail

/-!
The first h stages determine at least the nearest 95h control cells.
The row is defined by a finite computation per cell. The proof of
eventual exact agreement with the 12238-periodic tail supplies no
effective radius as a function of the two input registers.
-/
namespace Rule30.Two.Reach.Fast.Sparse
open Feedback.Five (Device packet)
open Feedback.Five.Dwell (profile)
open Feedback.Five.Latch Feedback.Five.Latch.Once
open Feedback.Control
open Ray (Table State)
open First.Resident (Exterior reach)

variable {m : Nat} (p : Table m) (s : State m)

def seed (h : Nat) : Row := fun i =>
  if i<0 then Dense.load (guide p s h).tape profile i
  else if i<8 then (packet 4).testBit i.toNat else false

def need (i : Int) := ((-i).toNat+94)/95
def initial : Row := fun i => seed p s (need i) i

theorem start (h : Nat) : (guide p s h).Live (seed p s h) profile 4 := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i l
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem mono {k h : Nat} (l : k≤h) : turns s k≤turns s h := by
  induction h with
  | zero => rw [show k=0 by omega];omega
  | succ h ih =>
    by_cases g : k=h+1
    · rw [g];omega
    have := ih (by omega)
    have := grows s h
    omega

theorem share {k h : Nat} (l : k≤h) {i : Int} (lo : -19*↑(turns s k)≤i) :
    seed p s h i=seed p s k i := by
  induction h with
  | zero => rw [show k=0 by omega]
  | succ h ih =>
    by_cases e : k=h+1
    · rw [e]
    rw [← ih (by omega)]
    by_cases u : i<0
    · rw [seed,seed,if_pos u,if_pos u,guide,Device.seq,Device.tape_append]
      apply Dense.pins (guide p s h).safe (n:=0)
      · intro j hj jn;omega
      · change -↑(19*(guide p s h).cost+0:Nat)≤i
        rw [duration]
        have := mono s (k:=k) (h:=h) (by omega)
        omega
      exact u
    simp only [seed,if_neg u]

theorem segment (h : Nat) (i : Int) (lo : -19*↑(turns s h)≤i) :
    initial p s i=seed p s h i := by
  unfold initial
  rcases Nat.le_total h (need i) with l|l
  · exact share _ _ l lo
  have v := early s (need i)
  exact (share _ _ l (by unfold need at *;omega)).symm

theorem horizon (h : Nat) (t : Nat) (i : Int) (l : -19*↑(turns s h)≤i-t) :
    run (initial p s) t i=run (seed p s h) t i :=
  light_cone (fun j a _ => segment p s h j (by omega))

theorem empty {h : Nat} (e : candidates s h=[]) :
    seed p s (h+1)=seed p s h := by
  have z : (phase p s h).tape=delay.tape := by
    rw [phase,queries,pins,e,List.flatMap_nil,List.map_nil];rfl
  funext i
  by_cases g : i<0
  · rw [seed,seed,if_pos g,if_pos g,guide]
    change Dense.load ((guide p s h).tape++(phase p s h).tape) profile i=_
    rw [z,Device.tape_append]
    apply Dense.pins (guide p s h).safe (n:=(-i).toNat) (recycle.pins _)
    · omega
    exact g
  simp only [seed,if_neg g]

theorem settled {k : Nat} (e : ∀ h, k≤h → candidates s h=[]) (h : Nat) (l : k≤h) :
    initial p s=seed p s h := by
  funext i
  have fixed (r : Nat) : seed p s (h+r)=seed p s h := by
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc,empty p s (e _ (by omega)),ih]
  have v := early s (h+need i)
  rw [segment p s (h+need i) i (by unfold need at *;omega),fixed]

theorem support (s : State m) :
    ∃ r, ∀ p : Table m, Exterior (initial p s) r := by
  obtain ⟨k,e⟩ := First.Resident.last_depth s
  refine ⟨939+211*turns s k,fun p i l => ?_⟩
  rw [settled p s e k (by omega),seed,if_pos (by omega)]
  apply Feedback.Five.Dwell.prefix_tail (guide p s k).safe
  change i < -939-211*↑(guide p s k).cost
  rw [duration]
  omega

def patch (r : Nat) : Encoding :=
  Feedback.patch Feedback.period (fun _ => -↑(reach r)) (fun _ => reach r+8)
    (fun _ => initial p s)

theorem finite_patch (s : State m) : ∃ r, ∀ p : Table m, (patch p s r).row []=initial p s := by
  obtain ⟨r,e⟩ := support s
  refine ⟨r,fun p => ?_⟩
  apply Feedback.patched
  · intro i hi
    change i < -↑(reach r) at hi
    have v : r≤reach r := by unfold reach;omega
    rw [e p i (by omega),Feedback.Five.Dwell.profile,if_pos (by unfold reach at hi;omega),
      Recurrent.ground,if_pos (by unfold reach at hi;omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,reach]
    congr 1
    unfold reach at hi
    omega
  intro i hi
  change -↑(reach r)+↑(reach r+8:Nat)≤i at hi
  rw [initial,seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Two.Reach.Fast.Sparse
