import Rule30.TrackBeaconCatchLine

/-! Finite patch with alternating and 26-periodic exteriors. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Station
set_option Elab.async false

theorem tail (t u i : Nat) (hi : 3*u≤i) :
    inverse t u i=decide ((i+u)%2=0) := by
  induction u generalizing i t with
  | zero => rfl
  | succ u ih =>
    let j := i-3
    have l : 3*u≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let y := inverse (t+1) u
    let b := decide ((j+u)%2=0)
    have a : y j=b := ih _ _ l
    have c : y (j+1)=(!b) := by
      unfold y b
      rw [ih _ _ (by omega)]
      by_cases e : (j+u)%2=0
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have d : y (j+2)=b := by
      unfold y b
      rw [ih _ _ (by omega),show (j+2+u)%2=(j+u)%2 by omega]
    have e : y (j+3)=(!b) := by
      unfold y
      rw [ih _ _ (by omega),show (j+3+u)%2=(j+1+u)%2 by omega,← ih (t+1) (j+1) (by omega)]
      exact c
    change (ladder t y (i+1)).1=_
    rw [h,ladder,ladder,ladder,ladder,e,d,c,a,four]
    unfold b
    rw [show (j+3+(u+1))%2=(j+u)%2 by omega]

def base (k n : Nat) : Int := -4*↑(cutoff n k)-8

def patch (k : Nat) (w : List Bool) :=
  List.ofFn fun i : Fin (launch w.length k+234-base k w.length).toNat =>
    board k w (base k w.length+↑i.val)

def code (k : Nat) : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun w => base k w.length
  data := patch k

theorem left (k : Nat) (w : List Bool) (i : Int) (hi : i<base k w.length) :
    board k w i=decide (i%2=1) := by
  unfold base at hi
  rw [board,if_pos (by unfold port;omega),tail _ _ _ (by unfold port;omega)]
  by_cases l : i%2=1
  · rw [decide_eq_true l,decide_eq_true (by unfold port;omega)]
  rw [decide_eq_false l,decide_eq_false (by unfold port;omega)]

theorem right (k : Nat) (w : List Bool) (i : Int) (hi : launch w.length k+234≤i) :
    board k w i=(tile false).testBit ((i-launch w.length k)%26).toNat := by
  rw [board,if_neg (by unfold launch edge at hi;omega),raw]
  rw [if_neg (by omega),if_neg (by omega)];rfl

theorem encoded (k : Nat) (w : List Bool) : (code k).row w=board k w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i hi
    rw [left _ _ _ hi]
    have e : ∀ j, Station.code.left.read j=decide (j%2=0) := by
      intro j
      simp only [Station.code,Period.read,List.get_eq_getElem]
      by_cases g : j%2=0
      · simp [g]
      simp [show j%2=1 by omega]
    rw [e]
    unfold base at *
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have g : base k w.length≤launch w.length k := by unfold launch edge port base;omega
  rw [right _ _ _ (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  apply congrArg (Nat.testBit (tile false))
  omega

end Rule30.TrackBeacon.Line
