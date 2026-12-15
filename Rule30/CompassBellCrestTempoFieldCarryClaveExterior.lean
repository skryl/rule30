import Rule30.CompassBellCrestTempoFieldCarryClaveField

/-! The redundant inverse uses the same period-728 western exterior and blank eastern exterior, with a linear finite margin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


open Fir (view)

def stop (w : Word) := 14*(w.length+1)+4
def width (w : Word) := 728*(w.length+2)
def guarded : Encoding where
  left := exterior
  right := ⟨[false],by decide⟩
  start w := -↑(width w)
  data w := List.ofFn fun i : Fin (width w+32) => ideal w 0 (-↑(width w)+↑i.val)

variable {w : Word} {t j n k : Nat}

theorem empty (l : stop w≤t) : letter w t=false := by
  rw [letter];split
  · exact past _ (by unfold stop at l;omega)
  rfl

theorem onTail (w : Word) (n t : Nat) (l : stop w≤t) :
    track w n t=run base t (1-↑n) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rw [track,empty l,Bool.xor_false];rfl
    | n+2 =>
      rw [track,ih (n+1) (by omega) _ (by omega),ih (n+1) (by omega) _ l,
        ih n (by omega) _ l,run,Rule30.step,localRule,
        show 1-↑(n+1:Nat)-1=(1:Int)-↑(n+2:Nat) by omega,
        show 1-↑(n+1:Nat)+1=(1:Int)-↑n by omega]
      simp

theorem terminal (w : Word) : ideal w (stop w)=run base (stop w) := by
  funext i
  by_cases h : i≤1
  · rw [before _ _ _ h,onTail _ _ _ (Nat.le_refl _),show (1:Int)-↑(1-i).toNat=i by omega]
  exact east _ _ _ (by omega)

def West (w : Word) (t k : Nat) := Alto.Base (view (ideal w t) 8722) k

theorem stepBack (h : West w (t+1) k) : West w t (k+1) := by
  apply Alto.previous
  intro n l
  have g := h n l
  rw [Alto.atWest,view] at g
  rw [Alto.atWest,show Rule30.step (view (ideal w t) 8722)=view (Rule30.step (ideal w t)) 8722
      from Fir.view_run _ _ 1,view,carried,alter,if_neg (by omega)]
  exact g

theorem priorWall (h : West w t k) : West w 0 (k+t) := by
  induction t generalizing k with
  | zero => exact h
  | succ t ih =>
    rw [show k+(t+1)=k+1+t by omega]
    exact ih (stepBack h)

theorem prepared (w : Word) : West w 0 (stop w) := by
  rw [←Nat.zero_add (stop w)]
  apply priorWall
  intro n _
  rw [Alto.atWest,view,terminal,show (8722:Int)+(-8723-↑n)= -1-↑n by omega,(holds _).1,
    show phase (stop w)=8 by unfold phase stop;omega]
  rfl

theorem permanent (w : Word) (i : Int) (l : i< -↑(width w)) :
    ideal w 0 i=exterior.read (-↑(width w)-i-1).toNat := by
  have b := prepared w (-1-i).toNat (by unfold stop width at *;omega)
  rw [Alto.atWest,view,show (8722:Int)+(-8723-↑(-1-i).toNat)=i by omega,
    show Alto.backPhase (stop w)=4 by unfold Alto.backPhase stop;omega] at b
  rw [b,left_read]
  exact Mast.periodic (by unfold width at *;omega) (by omega) (by unfold width at *;omega)

attribute [local irreducible] width

theorem install (w : Word) : guarded.row w=ideal w 0 := by
  funext i
  rw [Encoding.row]
  simp only [guarded,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (permanent _ _ (by assumption)).symm
  split
  · rw [show -(↑(width w):Int)+↑(i- -↑(width w)).toNat=i by omega]
  have g : 32≤i := by omega
  have b : seed<2^i.toNat :=
    Nat.lt_of_lt_of_le (by decide : seed<2^32) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [east _ _ _ (by omega)]
  simp [Period.read,run,base,if_neg (by omega : ¬i<0),Nat.testBit_lt_two_pow b]

theorem sizeGuard (w : Word) : (guarded.data w).length=728*(w.length+2)+32 := by
  simp only [guarded,List.length_ofFn,width]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
