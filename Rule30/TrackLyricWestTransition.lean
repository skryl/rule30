import Rule30.TrackLyricWestControl

/-! No externally supplied phase, header lookup or restart instruction.
The first nonzero pair chooses the transition. A survey read of empty
starts the true program. An empty live queue instead gives a positive
raw high and locks the register. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1100

variable {p : CTS.Program} {w v : Word} {live a : Bool} {q i k n t : Nat}

theorem entry (a : Bool) : TrackPairRead.code (some a)=(a,true) := by cases a <;> rfl

theorem cross (h : q+(Queue.body w+1)=scale k (a::v))
    (r : start p (trace p w) q live)
    (choice : increment p q live a=n) (l : q<n) (y : legal w n) :
    start p (trace p w) n live := by
  have m := meet h r
  simp only [List.head?_cons,entry] at m
  obtain ⟨i,g,u,c⟩ := m
  obtain ⟨x,z⟩ := six q i (rangeA live true) p
  have b : exponent p q i (second live true)%4=2 := by
    cases live <;> simp only [exponent,second,stage,Bool.toNat_true,Bool.toNat_false] <;> omega
  apply jump u
  · rw [alarm,x];cases live <;> rfl
  · rw [c]
    unfold turn
    dsimp only
    rw [b,z,inverse g,x,if_neg (by decide : ¬(2:Nat)=0),if_pos rfl,
      show decide (4≤second live true)=live by cases live <;> decide,choice]
  apply forward ⟨k,_,h⟩ y g (wide p n) (rangeA ..) (rangeB ..)
  have := ordered (j:=0) g l
  have := rangeA live true
  unfold exponent
  omega

theorem activate (h : q+(Queue.body w+1)=scale k [])
    (r : start p (trace p w) q false)
    (choice : reopen p q=n) (l : q<n) (y : legal w n) :
    start p (trace p w) n true := by
  have m := meet h r
  simp only [List.head?_nil,TrackPairRead.code,show second false false=1 by rfl,show second true false=5 by rfl] at m
  obtain ⟨i,g,u,c⟩ := m
  obtain ⟨x,z⟩ := six q i (show 1<8 by decide) p
  have b : exponent p q i 1%4=1 := by omega
  apply jump u
  · rw [alarm,x];rfl
  · rw [c]
    unfold turn
    dsimp only
    rw [b,z,inverse g,x,if_neg (by decide : ¬(1:Nat)=0),
      if_neg (by decide : ¬(1:Nat)=2),if_pos rfl,choice]
  apply forward ⟨k,_,h⟩ y g (wide p n) (by decide) (rangeB ..)
  have := ordered (j:=0) g l
  have := rangeB true
  unfold exponent
  omega

theorem done (h : q+(Queue.body w+1)=scale k [])
    (r : start p (trace p w) q true) : ∃t,rings p (trace p w) t := by
  have m := meet h r
  simp only [List.head?_nil,TrackPairRead.code,show second false false=1 by rfl,show second true false=5 by rfl] at m
  obtain ⟨i,g,u,c⟩ := m
  unfold reach at u
  refine ⟨appointment p (exponent p q i 5),?_,?_⟩
  · exact test.mpr (congrArg (appointment p) u)
  rw [u,c,alarm,(six q i (by decide : 5<8) p).1]
  rfl

theorem bound (r : start p (trace p w) q live) (g : rings p (trace p w) t) : q<t := by
  apply Nat.lt_of_lt_of_le _ (before r g)
  have d : q<base p q := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_left _ (wide p q))
  have h : q<exponent p q 0 (stage live) := by unfold exponent slot;omega
  unfold appointment
  apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (positive p))
  have z : exponent p q 0 (stage live)<2^(exponent p q 0 (stage live)) := Nat.lt_two_pow_self
  omega

end Rule30.TrackLyric.West.Slots
