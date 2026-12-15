import Rule30.DoubleTapeThreeShortClock
import Rule30.DoubleTapeThreePairEdit

/-! One trit transition every 4,444 ticks. The stationary detector checks
all ticks including the infinite interval after terminal erasure. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
open PairTest (Gates Flags watch silent marked_hit)
set_option Elab.async false

open Ruler

variable {g : Gates} {x y : Flags} {n i t : Nat} {q : State} {u : Row}

def Ready (u : Row) (g : Gates) (x y : Flags) (q : State) (n : Nat) :=
  Down u (Finish.load (stream g x y n) 0 (11*n+4)) ∧ Mode u q

theorem Ready.same (h : Ready u g x y q n) :
    ∃ v, Live v (stream g x y n) 0 q ∧
      ∀ (t : Nat) (j : Int), (-406:Int)-404*↑(11*n+4:Nat)+↑t≤j → run u t j=run v t j := by
  obtain ⟨v,f,e⟩ := Finish.cover (stop g x y n) h.1 h.2
  refine ⟨v,f,?_⟩
  intro t j lo
  have a := Ruler.same e t (j-t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at a

theorem Ready.read (h : Ready u g x y q n) (le : i≤n) :
    Mode (run u (4444*i)) (eval (tables g x y) q i) := by
  obtain ⟨v,f,e⟩ := h.same
  have w := (f.advance (11*i)).2
  rw [state_at _ _ _ _ le,show 404*(11*i)=4444*i by omega] at w
  exact w.copy (fun _ _ => e _ _ (by omega))

theorem Ready.past (h : Ready u g x y q n) (le : 404*(11*n+4)≤t) :
    ¬watch.fires (run u t) := by
  obtain ⟨v,f,e⟩ := h.same
  have w := (f.advance (11*n+4)).2
  rw [park] at w
  have a := (Finish.consume h.1 h.2).1
  rw [show t=404*(11*n+4)+(t-404*(11*n+4)) by omega,run_add]
  exact silent a (w.copy (fun _ _ => e _ _ (by omega))) _

set_option maxRecDepth 3000 in
theorem Ready.exact (h : Ready u g x y q n) (t : Nat) :
    watch.fires (run u t) ↔
      ∃ i, i≤n ∧ t=4444*i ∧ eval (tables g x y) q i=2 := by
  by_cases le : 404*(11*n+4)≤t
  · exact iff_of_false (h.past le) (fun ⟨i,_,_,_⟩ => by omega)
  obtain ⟨v,f,e⟩ := h.same
  have same : watch.fires (run u t) ↔ watch.fires (run v t) := by
    constructor
    · intro a j
      rw [←e _ _ (by change (-406:Int)-404*↑(11*n+4:Nat)+↑t≤ -407+↑j.val;omega),a j]
    intro a j
    rw [e _ _ (by change (-406:Int)-404*↑(11*n+4:Nat)+↑t≤ -407+↑j.val;omega),a j]
  rw [same,marked_hit f]
  constructor
  · rintro ⟨i,rfl,a,b,c⟩
    have l := (marker g x y n i (by omega)).mp ⟨a,b⟩
    refine ⟨i/11,by omega,by omega,?_⟩
    rw [←state_at g x y q (by omega : i/11≤n),show 11*(i/11)=i by omega,c]
  rintro ⟨i,r,rfl,w⟩
  obtain ⟨a,b⟩ := (marker g x y n (11*i) (by omega)).mpr (by omega)
  exact ⟨11*i,by omega,a,b,(state_at g x y q r).trans w⟩

def initial (g : Gates) (x y : Flags) (q : State) (n : Nat) :=
  Finish.mount (stream g x y n) q (11*n+4)

theorem installed (g : Gates) (x y : Flags) (q : State) (n : Nat) :
    Ready (initial g x y q n) g x y q n := Finish.mounted _ _ _

theorem Ready.edit (h : Ready u g x y 1 n) : Ready (PairTest.clear u) g x y 0 n := by
  refine ⟨?_,PairTest.changed h.2⟩
  intro j lo
  rw [shift,PairTest.clear,if_neg (by omega)]
  exact h.1 j lo

/-- The first terminal visit agrees with the existing 23-key program.
Both encoders may use any continuation after that visit. -/
theorem agree (g : Gates) (x y : Flags) (q : State) (i : Nat)
    (past : ∀ j<i, eval (PairTest.tables g x y) q j≠2) :
    eval (tables g x y) q i=eval (PairTest.tables g x y) q i := by
  induction i with
  | zero => simp only [eval]
  | succ i ih =>
    have a := past i (by omega)
    simp only [eval]
    rw [ih (fun j h => past j (by omega))]
    exact (correct (g i) (x i) (y i) _ a).trans (PairTest.correct _ _ _ _ a).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
