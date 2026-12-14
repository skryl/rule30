import Rule30.WatchHeadSlotsEdit

/-!
Ordinary inputs can differ in one logical reservation while having
identical initial amounts. The passive adjustment never affects any
ray of the scan. The single changed reservation gives a permanent
difference on its ray, with every higher scan ray unchanged at
every tick.
-/
namespace Rule30.HeadSlots
open HeadContact
open HeadEquity (marks cross)
open HeadRates (shift)
open Quad.Hidden (bank)
open Ruler (frame same add front)

private theorem top (n : Nat) (i : Int) (hi : i≥0) :
    shift (base n) 372 i=bank (fun j => marks n (j+1)) i := by
  rw [shift,high _ _ (by omega),bank,bank,
    show (i+372)/372=i/372+1 by omega,show (i+372)%372=i%372 by omega]

theorem isolated (n m t : Nat) (i : Int) (hi : i<372) :
    frame (base n) t i=frame (base m) t i := by
  have l (j : Int) (hj : j<0) : shift (base n) 372 j=shift (base m) 372 j := by
    rw [shift,shift,base,base]
    split
    · rfl
    rw [bank,bank,show (j+372)/372=0 by omega,show marks n 0=true by simp [marks],
      show marks m 0=true by simp [marks]]
  have g := Quad.Hidden.sealed (top n) (top m) l t (i-372) (by omega)
  rwa [cross,cross,shift,shift,show i-372+(372+↑t)=i+↑t by omega] at g

theorem taps (n m i : Nat) : (train n).distance i=(train m).distance i := by
  have hit (a : Nat) := ((stops_iff ((train a).pulse _) (by
    have := ((train a).bounds i).1;omega)).1 ((train a).stop i 0)).2
  have g (a b : Nat) : (train b).distance i≤(train a).distance i := by
    by_cases e : (train a).distance i<(train b).distance i
    · have s := (train b).clear i (2*0+1) (33-↑((train a).distance i))
        (by change (33:Int)-_ < _;omega)
        (by have := ((train a).bounds i).1;change _ < (33:Int);omega)
      have q := hit a
      change frame (base a) (46*_) (33-↑((train a).distance i))=true at q
      rw [isolated a b _ _ (by omega)] at q
      exact False.elim (Bool.noConfusion (s.symm.trans q))
    omega
  exact Nat.le_antisymm (g m n) (g n m)

theorem raised (n i : Nat) :
    Rightmost ((train n).phase (2^i)) (train n).seed ((train n).ray i) := by
  have u := ((train n).bounds i).1
  have a := (train n).armed i 1
  have g := (train n).value i 1
  rw [Nat.mul_one] at a g
  refine ⟨?_,a⟩
  rw [g,(train n).start.2 _ (by unfold Train.ray;omega)]
  decide

theorem compare (n m q i t : Nat) :
    let j := (train n).ray i
    let x := frame ((train n).phase q) t
    let y := frame ((train m).phase (q+2^i)) t
    x j≠y j ∧ ∀ l,j<l → l<372 → x l=y l := by
  have a := front (front (raised n i) (46*q)) t
  have b (l : Int) (u : l<372) :
      frame ((train m).phase (q+2^i)) t l=
        frame (frame ((train n).phase (2^i)) (46*q)) t l := by
    change frame (frame (base m) (46*(q+2^i))) t l=
      frame (frame (frame (base n) (46*2^i)) (46*q)) t l
    rw [Nat.add_comm q,Nat.mul_add,←add (base n),←add,←add]
    exact isolated _ _ _ _ u
  dsimp only
  constructor
  · rw [b _ (by change (33:Int)-_ < _;omega)]
    exact Ne.symm a.1
  intro l d u
  rw [b _ u]
  exact (a.2 _ d).symm

end Rule30.HeadSlots
