import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhase

/-! The same ranks are available on both physical inputs. We use
the search on the zero input for every location and threshold. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (Agree ray)
open Rail (Pair)

def position (n : Nat) := dest (input false) 5 n

def thresholdAt (n : Nat) := fromTime (input false) 5 n

theorem awake (q : Bool) (n u : Nat) (l : thresholdAt n≤u) :
    Active (input q) u (position n) (span n) := by
  cases q with
  | false => exact active (loaded false) n u l
  | true =>
    have g := active (loaded false) n (u+4)
      (Nat.le_trans l (Nat.le_add_right u 4))
    obtain ⟨a,b,c⟩ := g
    rw [shift] at a
    rw [show u+4+span n=u+span n+4 by omega,shift,shift] at b c
    exact ⟨a,b,c⟩

theorem shared (q : Bool) (n : Nat) : dest (input q) 5 n=position n := by
  let u := max (fromTime (input q) 5 n) (thresholdAt n)
  exact Trio.unique (active (loaded q) n u (Nat.le_max_left _ _))
    (awake q n u (Nat.le_max_right _ _))

theorem first : position 0=30 := (Trio.positions (loaded false)).1

theorem second : position 1=118 := (Trio.positions (loaded false)).2

theorem increasing {i j : Nat} (l : i<j) : position i<position j :=
  taller (alignedRow (loaded false)) l

theorem unbounded (n : Nat) : n+30≤position n := by
  induction n with
  | zero => rw [first];decide
  | succ n ih =>
    have z : position n<position (n+1) := increasing (Nat.lt_succ_self n)
    omega

theorem pair (q : Bool) {i n : Nat} (l : i<n) :
    Pair (input q) (thresholdAt n) (position i) (position n) (span i) (span n) := by
  have p := Rail.positions (loaded false) l
  have c : thresholdAt i≤thresholdAt n :=
    Nat.add_le_add_left (settled (alignedRow (loaded false)) (Nat.le_of_lt l)) _
  exact ⟨p.order,p.small,p.large,p.ratio,
    fun u a => awake q i u (Nat.le_trans c a),awake q n⟩

theorem paired (q : Bool) {n : Nat} (l : 0<n) :
    Pair (input q) (thresholdAt n) 30 (position n) 4 (span n) := by
  have h := pair q l
  rw [first,show span 0=4 by rfl] at h
  exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
