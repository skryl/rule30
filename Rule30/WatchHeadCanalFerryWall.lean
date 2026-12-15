import Rule30.WatchHeadCanalFerryCell

/-! The 22-bit launch word extends west to a preperiod of one
and a period of 120. The entire lower half regenerates. -/
namespace Rule30.Cable.Ferry
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
open Dual.Guard (reading)

def cycle := 0xfed54093f9141e321fa8a47c3d75e4
def wall (j : Int) := if j = -1 then false else cycle.testBit ((-2-j)%120).toNat
def medium (m : Int) : Row := fun i => wall (i-m)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem regenerate : ∀k : Fin 121,
    (walk (word wall (-23-↑k.val) 23) 11).testBit 0=wall (-9-↑k.val) := by
  decide +kernel

theorem shape : word wall (-22) 22=plate := by decide +kernel

theorem mouth : ∀k : Fin 8,wall (-8+↑k.val)=(19:Nat).testBit k.val := by decide +kernel

theorem matchWord {x y : Row} {a b : Int} {n : Nat}
    (h : ∀i : Int,0≤i → i<↑n → x (a+i)=y (b+i)) :
    word x a n=word y b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have e := h 0 (by omega) (by omega)
    simp only [Int.add_zero] at e
    rw [word,word,e,ih (a:=a+1) (b:=b+1) (by
       intro i l r
       rw [Int.add_assoc,Int.add_assoc]
       exact h _ (by omega) (by omega))]

private theorem congruent (a b : Int) (la : a < -1) (lb : b < -1) (e : a%120=b%120) :
    wall a=wall b := by
  rw [wall,wall,if_neg (by omega),if_neg (by omega),show (-2-a)%120=(-2-b)%120 by omega]

theorem behind (j : Int) (l : j < -11) :
    (walk (word wall (j-11) 23) 11).testBit 0=wall (j+3) := by
  by_cases e : j = -12
  · rw [e];exact regenerate 0
  let k : Fin 121 := ⟨((-13-j)%120+1).toNat,by omega⟩
  have m : 1≤(↑k.val : Int) ∧ j%120=(-12-↑k.val)%120 := by
    dsimp [k];omega
  rw [matchWord (y:=wall) (b:=-23-↑k.val)
    (fun i u v => congruent _ _ (by omega) (by omega) (by omega)),
    regenerate k,congruent _ (j+3) (by omega) (by omega) (by omega)]

theorem lower (m i : Int) (l : i<m-11) :
    run (medium m) 11 i=medium (m-3) i := by
  have q := reading (medium m) (i-11) 11 (w:=23) (k:=0) (by decide)
  rw [show i-11+↑(11:Nat)+↑(0:Nat)=i by omega,
      matchWord (y:=wall) (b:=i-m-11) (fun j _ _ => by unfold medium;congr 1;omega),
      behind _ (by omega)] at q
  rw [←q,medium,show i-(m-3)=i-m+3 by omega]

theorem launch (m : Int) : word (medium m) (m-22) 22=plate := by
  rw [matchWord (y:=wall) (b:=-22) (fun j _ _ => by unfold medium;congr 1;omega),shape]

end Rule30.Cable.Ferry
