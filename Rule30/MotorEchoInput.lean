import Rule30.MotorLanding
import Rule30.CompassProbe

/-! Encode counts one and two by a single literal cell. A positive
marker is five bits. A later marker may remain in its arbitrary wake. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Rotor.Front.Pair

abbrev Program := Nat → Bool

def extent (c : Nat) := if c=1 then 2 else c

def source (p : Program) (c : Nat) : Row := fun i =>
  if c=1 ∧ i=200 then false else Compass.seed p (extent c) i

theorem source.left (p : Program) (a b : Nat) (j : Int) (lo : j<0) :
    source p a j=source p b j := by
  rw [source,source,if_neg (by omega),if_neg (by omega),Compass.seed.left _ _ (extent b) _ lo]

theorem source.right (p : Program) (c : Nat) (j : Int) (hi : Compass.gap (extent c)+31≤j) :
    source p c j=false := by
  rw [source]
  split
  · rfl
  exact Compass.seed.right p _ _ hi

theorem source.input (p : Program) :
    source p 1 200=false ∧ source p 2 200=true ∧
    ∀ i : Int, i≠200 → source p 1 i=source p 2 i := by
  refine ⟨rfl,?_,?_⟩
  · change Compass.seed p 2 200=true
    rw [Compass.seed,if_neg (by decide),if_pos (by decide)]
    decide
  intro i hi
  rw [source,source,if_neg (by omega),if_neg (by omega)]
  rfl

private theorem packet (p : Program) : Compass.Head .right (source p 1) 197 := by
  refine ⟨?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  intro i hi
  change i<5 at hi
  change source p 1 (197+↑i)=(17:Nat).testBit i
  rw [source]
  split
  · rename_i e
    rw [show i=3 by omega]
    decide
  rename_i e
  change Compass.seed p 2 (197+↑i)=_
  rw [Compass.seed,if_neg (by omega),if_pos (by change 197+↑i<(399:Int);omega)]
  exact (show ∀ i : Fin 5, i.val≠3 →
    Compass.stock 0 (197+↑i.val)=(17:Nat).testBit i.val by decide +kernel) ⟨i,hi⟩ (by dsimp;omega)

theorem installed (p : Program) (c : Nat) : Compass.Active p 0 c (source p c) := by
  by_cases one : c=1
  · subst c
    refine ⟨⟨?_,packet p⟩,?_⟩
    · intro j lo hi
      change j<197 at hi
      rw [source,if_neg (by omega)]
      exact (Compass.initial p 2).1.1 j lo (by change j<399;omega)
    intro d
    rw [source,if_neg (by omega)]
    exact (Compass.initial p 2).2 d
  have e : source p c=Compass.seed p c := by
    funext j
    simp [source,extent,one]
  rw [e]
  exact Compass.initial p c

theorem active (p : Program) (c n : Nat) :
    Compass.Active p n (Compass.count p c n) (Compass.checkpoint (source p c) n) :=
  (installed p c).orbit n

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
