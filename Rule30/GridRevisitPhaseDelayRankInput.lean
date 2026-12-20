import Rule30.GridRevisitPhaseDelayRankField

/-!
The first match k chooses a prefix of the independently set stream w.
Each earlier zero supplies 32 full delay units and each earlier one
supplies 31. The common exteriors have periods 210018 and 1246.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
open HiddenTile HiddenFollow HiddenFollow.Phase
open Pair (Bits Initial)
open Bridge (Arrival)
open Ruler (frame)

def sparse (f : Bits) : Bits := fun i => if i%91=0 then f (i/91) else false
def stretch (w : Bits) : Bits := fun i => !w (i/91)
def length (w : Bits) (k : Nat) := 31*k+weight (fun i => !w i) k
def base (k : Nat) : Int := 632+113386*↑k
def row (f g w : Bits) :=
  tape 632 (Pair.Converter.install (-132) field (fun _ => false) (fun _ => false))
    (sparse f) (sparse g) (stretch w)

theorem balance (w : Bits) (k : Nat) : length w k+weight w k=32*k := by
  unfold length
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [weight,weight]
    have z : (!w k).toNat+(w k).toNat=1 := by cases w k <;> decide
    omega

theorem parity (w : Bits) (k : Nat) :
    toggle true (length w k)=decide (weight w k%2=0) := by
  have q := balance w k
  rw [toggle]
  by_cases h : weight w k%2=0
  · rw [decide_eq_true h,decide_eq_false (by omega : ¬length w k%2=1)]
    rfl
  rw [decide_eq_false h,decide_eq_true (by omega : length w k%2=1)]
  rfl

theorem tally (w : Bits) (k : Nat) :
    weight (stretch w) (91*k)=91*weight (fun i => !w i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have more (i : Nat) (l : i≤91) :
        weight (stretch w) (91*k+i)=91*weight (fun i => !w i) k+i*(!w k).toNat := by
      induction i with
      | zero => simpa using ih
      | succ i h =>
        rw [←Nat.add_assoc,weight,h (by omega),stretch,show (91*k+i)/91=k by omega,
          Nat.succ_mul i,Nat.add_assoc]
    rw [show 91*(k+1)=91*k+91 by omega,more 91 (by decide),weight,Nat.mul_add]

variable {f g : Bits} {k : Nat}

theorem sparse_match (h : Initial f g k) : Initial (sparse f) (sparse g) (91*k) := by
  constructor
  · simp only [sparse,show 91*k%91=0 by omega,if_true,show 91*k/91=k by omega]
    exact h.1
  intro i l
  by_cases e : i%91=0
  · rw [sparse,sparse,if_pos e,if_pos e]
    exact h.2 _ (by omega)
  rw [sparse,if_neg e,Bool.false_and]

theorem installed (f g w : Bits) : Holds (row f g w) 632 (sparse f) (sparse g) (stretch w) :=
  held _ _ _ _ _

theorem head (f g w : Bits) : Strip (row f g w) (-132) 764 (Pair.Converter.level 0) := by
  intro i l
  rw [row,tape,if_pos (by omega)]
  exact Pair.Converter.body _ _ _ _ i l

theorem west (f g w : Bits) (i : Int) (l : i< -132) : row f g w i=field i := by
  rw [row,tape,if_pos (by omega),Pair.Converter.west _ _ _ _ _ l]

theorem tails (f g w : Bits) (m : Nat)
    (e : ∀j,m≤j → f j=false ∧ g j=false ∧ w j=false) :
    (∀i,i< -2520 → row f g w i=bank 48 (-2521-i).toNat) ∧
    (∀i,base m≤i → row f g w i=(slot false false true).testBit ((i-632)%1246).toNat) := by
  constructor
  · intro i l
    rw [west _ _ _ _ (by omega),left i l]
  intro i l
  have z := e ((i-632).toNat/1246/91) (by unfold base at l;omega)
  rw [row,tape,if_neg (by unfold base at l;omega)]
  dsimp only
  rw [sparse,sparse,stretch,z.1,z.2.1,z.2.2,ite_self]
  rfl

theorem pulse (h : Initial f g k) (w : Bits) :
    Arrival (row f g w) (-132) 22 State.low (744+3094*length w k) := by
  have a := (installed f g w).cross (sparse_match h)
  rw [duration,tally] at a
  have z := receive (head f g w) a
  rwa [show 744+34*(31*(91*k)+91*weight (fun i => !w i) k)=
    744+3094*length w k by unfold length;omega] at z

theorem silent (h : ∀i,(f i && g i)=false) (w : Bits) (t : Nat) :
    Border (frame (row f g w) t) (-132) (22+t) := by
  have e (i : Nat) : (sparse f i && sparse g i)=false := by
    rw [sparse,sparse]
    split
    · exact h _
    rfl
  exact Pair.Converter.before (head f g w) ((installed f g w).silent e t)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
