import Rule30.ForwardLoomBarrierEdge

/-! The final Flare protection tolerates unrestricted eastern
changes at every tick, even after the signal reaches the detector. -/
namespace Rule30.ForwardLoom.Barrier
open Rotor.Front.Pair.Compass.Queue.Flare
open Scale (detector)
open Center.Reverse (word)

def west (x : Row) : Row := fun i => x (i-15-40)

private theorem copies {x y : Row} {j : Nat} (a : Rounds.Protected x 0 j)
    (h : ∀ i<15,y i=x i) : Rounds.Protected y 0 j := by
  have g (k : Nat) (p : Int) (l : p+↑k≤15) : word y p k=word x p k := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => rw [word,word,h _ (by omega),ih _ (by omega)]
  constructor
  · intro i hi
    rw [h _ (by unfold gate at hi;omega)]
    exact a.1 i hi
  rw [g _ _ (by unfold gate;omega)]
  exact a.2

private theorem avoid : ∀ d : Fin 11, ¬∀ i : Fin 15,
    Scale.mark.testBit i.val=bit (18+39*↑d.val+(-15+↑i.val)) := by
  decide +kernel

variable {X : Nat → Row} {B : Int} {a : Nat}

theorem Safe.rest (h : Safe X B) (l : 0≤B)
    (e : ∀ i< -40,X a i=Balance.west i) (t : Nat) :
    ¬detector.fires (X (a+t)) := by
  have z : Escort.Closed (fun i => X a (i-40)) := by
    intro i hi
    dsimp only
    rw [e _ (by omega),Balance.west,Int.sub_add_cancel]
  have g : Rounds.Protected (west (X (a+t))) 0 t := by
    induction t with
    | zero => exact z.begin
    | succ t ih =>
      apply copies (Rounds.persist ih 1)
      intro i u
      rw [west,←Nat.add_assoc,h _ _ (by omega)]
      change step (X (a+t)) (i-15-40)=step (west (X (a+t))) i
      rw [step,step,west,west,west]
      congr 2 <;> omega
  intro f
  apply avoid ⟨t%11,by omega⟩
  intro i
  have v := g.1 (-9+↑i.val) (by unfold gate;omega)
  have b := (Scale.fires (X (a+t)) 0).mp f i.val (by omega)
  rw [Ruler.origin,Int.natCast_zero,Int.sub_zero] at b
  rw [west,show (-9:Int)+↑i.val-15-40= -64+↑i.val by omega,
    show (-9:Int)+↑i.val-gate 0= -15+↑i.val by unfold gate;omega] at v
  exact b.symm.trans v

end Rule30.ForwardLoom.Barrier
