import Rule30.HiddenTileStation
import Rule30.Simulation

/-!
The initial row for a chosen carrier length. Only the two high cells of
one hidden tile depend on the label. Backwards construction uses the
length and the idle interface, with no subsequent control or edits.
-/
namespace Rule30.HiddenTile.Station

def seed (n : Nat) (b : Bool) : Row := fun i =>
  if i<port n then rewind 0 (moment n) (port n-i-1).toNat else above n b i

theorem calibration (n : Nat) (b : Bool) : Calibrated (seed n b) n := by
  intro i
  rw [seed,if_pos (by omega),show (port n-(port n-↑i-1)-1).toNat=i by omega]

theorem upper (n : Nat) (b : Bool) : Upper (seed n b) n b := by
  intro i hi
  rw [seed,if_neg (by omega)]

theorem single (n : Nat) (i : Int) :
    seed n false i≠seed n true i ↔ i=lip n-2 ∨ i=lip n-1 := by
  rw [seed,seed]
  by_cases a : i<port n
  · rw [if_pos a,if_pos a]
    simp only [ne_eq,not_true_eq_false,false_iff]
    unfold lip;omega
  rw [if_neg a,if_neg a,above,above]
  by_cases v : i<lip n
  · rw [if_pos v,if_pos v,braid,braid,labels,labels]
    by_cases z : (i-lip n)/26= -1
    · rw [decide_eq_true z,Bool.false_and,Bool.true_and,lane,lane]
      let k := ((i-lip n)%26).toNat
      have values : ∀ k : Fin 26, (tile false).testBit k.val≠(tile true).testBit k.val ↔
          k.val=24 ∨ k.val=25 := by decide +kernel
      have e := values ⟨k,by unfold k;omega⟩
      change (tile false).testBit k≠(tile true).testBit k ↔ _
      rw [e]
      dsimp only [k];omega
    rw [decide_eq_false z,Bool.and_false,Bool.and_false]
    simp only [ne_eq,not_true_eq_false,false_iff]
    omega
  rw [if_neg v,if_neg v]
  simp only [ne_eq,not_true_eq_false,false_iff]
  omega

theorem four : ∀ z : Bool × Bool, ∀ b : Bool,
    (prepend (prepend (prepend (prepend z b) (!b)) b) (!b)).1=b := by
  rintro ⟨a,c⟩ b
  cases a <;> cases c <;> cases b <;> rfl

theorem tail (t u i : Nat) (hi : 6+3*u≤i) :
    rewind t u i=decide ((i+u)%2=0) := by
  induction u generalizing i t with
  | zero =>
    rw [rewind,target,Nat.add_zero]
    by_cases e : i%2=0
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  | succ u ih =>
    let j := i-3
    have l : 6+3*u≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let y := rewind (t+1) u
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

def edge (n : Nat) : Int := -4*↑(moment n)-8

theorem lower (n : Nat) (b : Bool) (i : Int) (hi : i<edge n) :
    seed n b i=decide (i%2=1) := by
  unfold edge at hi
  rw [seed,if_pos (by unfold port;omega),tail _ _ _ (by unfold port;omega)]
  by_cases a : i%2=1
  · rw [decide_eq_true a,decide_eq_true (by unfold port;omega)]
  rw [decide_eq_false a,decide_eq_false (by unfold port;omega)]

theorem triggerBits : ∀ i : Fin 156, trigger.testBit i.val =
    if i.val=11 then true else (tile false).testBit (i.val%26) := by decide +kernel

theorem reference (n : Nat) (i : Int) : carrier n i =
    if i=start n+11 then true else lane false 0 (i-start n) := by
  rw [carrier]
  split
  · rw [if_neg (by omega)]
  split
  · have g := triggerBits ⟨(i-start n).toNat,by omega⟩
    have e : (i-start n).toNat%26=((i-start n)%26).toNat := by omega
    dsimp only at g
    rw [g,e]
    split
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)];rfl
  rw [if_neg (by omega)]

/-- The launch line is one physical cell. -/
def board (n : Nat) (a b : Bool) : Row := fun i =>
  if i=start n+11 then a else seed n b i

theorem powered (n : Nat) (b : Bool) : board n true b=seed n b := by
  funext i
  rw [board]
  split
  · rw [upper n b _ (by unfold start lip at *;omega),above,
      if_neg (by unfold start at *;omega),reference,if_pos (by omega)]
  rfl

theorem boardLower (n : Nat) (a b : Bool) :
    Calibrated (board n a b) n := by
  intro i
  rw [board,if_neg (by unfold start lip;omega)]
  exact calibration n b i

theorem triggerOnly (n : Nat) (b : Bool) (i : Int) :
    board n false b i≠board n true b i ↔ i=start n+11 := by
  by_cases h : i=start n+11 <;> simp [board,h]

theorem labelOnly (n : Nat) (a : Bool) (i : Int) :
    board n a false i≠board n a true i ↔ i=lip n-2 ∨ i=lip n-1 := by
  by_cases h : i=start n+11
  · rw [board,board,if_pos h,if_pos h]
    simp only [ne_eq,not_true_eq_false,false_iff]
    unfold start at h;omega
  rw [board,board,if_neg h,if_neg h,single]

theorem top (n : Nat) (a b : Bool) (i : Int) (hi : start n+26≤i) :
    board n a b i=(tile false).testBit ((i-start n)%26).toNat := by
  rw [board,if_neg (by omega),upper n b _ (by unfold start lip at hi;omega),above,
    if_neg (by unfold start at hi;omega),reference,if_neg (by omega)]
  rfl

end Rule30.HiddenTile.Station
