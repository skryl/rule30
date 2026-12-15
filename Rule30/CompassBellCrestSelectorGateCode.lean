import Rule30.CompassBellCrestSelectorGateRewind

namespace Rule30.HiddenTile.Difference.Gate
open Balance (launch)

def board (a b : Bool) (k : Nat) (w : List Bool) : Row := fun i =>
  if i<gate k w.length then rewind a b 0 (stop k w.length) (gate k w.length-i-1).toNat
  else Difference.board k w i

def base (k n : Nat) : Int := -4*↑(stop k n)-34

def patch (a b : Bool) (k : Nat) (w : List Bool) :=
  List.ofFn fun i : Fin (launch k w.length+234-base k w.length).toNat =>
    board a b k w (base k w.length+↑i.val)

def code (a b : Bool) (k : Nat) : Encoding where
  left := west
  right := Station.code.right
  start := fun w => base k w.length
  data := patch a b k

variable (a b : Bool) (k : Nat) (w : List Bool)

theorem lower : Lower (board a b k w) k w.length a b := by
  intro i
  rw [board,if_pos (by omega),show (gate k w.length-(gate k w.length-↑i-1)-1).toNat=i by omega]

theorem upper : Calibrated (board a b k w) k w := by
  have e := Difference.upper k w
  constructor
  · apply Balance.cold
    have h := Balance.strip (r:=[]) (by rw [List.append_nil];exact e.1 :
      Pace.Cold (Difference.board k w) (launch k w.length) 0 (pathTo k w++[]))
    rw [place] at h ⊢
    intro i hi
    rw [board,if_neg (by omega)]
    exact h i hi
  intro i hi
  rw [board,if_neg (by unfold gate launch Balance.port Balance.time stop;omega)]
  exact e.2 _ hi

theorem left (i : Int) (hi : i<base k w.length) :
    board a b k w i=decide (i%2=0) := by
  unfold base at hi
  rw [board,if_pos (by unfold gate;omega),tail _ _ _ (by unfold gate;omega)]
  by_cases l : i%2=0
  · rw [decide_eq_true l,decide_eq_true (by unfold gate;omega)]
  rw [decide_eq_false l,decide_eq_false (by unfold gate;omega)]

theorem right (i : Int) (hi : launch k w.length+234≤i) :
    board a b k w i=(tile false).testBit ((i-launch k w.length)%26).toNat := by
  rw [board,if_neg (by unfold gate stop launch Balance.port Balance.time at *;omega)]
  exact Difference.right _ _ _ hi

theorem encoded : (code a b k).row w=board a b k w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i hi
    rw [left a b k w _ hi]
    have e : ∀ j, west.read j=decide (j%2=1) := by
      intro j
      simp only [west,Period.read,List.get_eq_getElem]
      by_cases g : j%2=1
      · simp [g]
      simp [show j%2=0 by omega]
    rw [e]
    unfold base at *
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have g : base k w.length≤launch k w.length := by
    unfold launch Balance.port Balance.time base stop;omega
  rw [right a b k w _ (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

end Rule30.HiddenTile.Difference.Gate
