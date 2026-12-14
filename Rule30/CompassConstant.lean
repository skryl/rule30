import Rule30.CompassProgram

/-!
Every eventually periodic sequence of instructions uses fixed
exteriors, independent of the whole initial right word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler
open Motion (Tape)

def Cyclic (p : Program) (i r : Nat) := ∀ k, i≤k → p (k+r)=p k

variable {p : Program} {i r : Nat}

theorem Cyclic.blocks (h : Cyclic p i r) (u : Tape) (k : Nat) :
    build p u (i+r) k=build p u i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [build,build,h i (by omega),show i+r+1=i+1+r by omega,
      ih (show Cyclic p (i+1) r from fun j hj => h _ (by omega))]

theorem Cyclic.same (h : Cyclic p i r) : tape p (i+r)=tape p i := by
  funext d
  rw [tape,tape,h.blocks]

theorem Cyclic.exterior (h : Cyclic p i r) (pos : 0<r) :
    ∃ (a : Int) (b : Nat), 0<b ∧ ∀ w : Nat,
      (∀ j<a, start (tape p 0) w (j-b)=start (tape p 0) w j) ∧
      ∀ j : Int, w.log2+203≤j → start (tape p 0) w j=false := by
  let x := start (tape p 0) 0
  have left (k : Nat) (j : Int) (lo : j< -2634*k) :
      frame x (2634*k) j=tape p k (-1-j-2634*k).toNat := by
    have a := (runForever p 0 k).1.2 (-1-j-2634*k).toNat
    rwa [epoch,show (-1:Int)-↑(-1-j-2634*k).toNat=j+↑(2634*k:Nat) by omega] at a
  have e : Pulse.eventuallyRepeats x := by
    apply Pulse.half_period (2634*(i+r)) (2634*i) (2634*r) (-↑(2634*(i+r):Nat)) (by omega)
    intro j lo
    rw [left _ _ (by omega),left _ _ (by omega),h.same]
    congr 2
    omega
  obtain ⟨a,b,hb,v⟩ := e
  refine ⟨min a 0,b,hb,fun w => ⟨?_,?_⟩⟩
  · intro j lo
    have q := v j (by omega)
    unfold x start at *
    rw [if_pos (by omega),if_pos (by omega)] at q ⊢
    exact q
  intro j hi
  rw [start,if_neg (by omega),input,seed,if_neg (by omega)]
  exact Watched.short w _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
