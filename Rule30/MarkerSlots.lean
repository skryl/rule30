import Rule30.MarkerBackground

/-!
A stationary alarm sensitive to any of a family of independently armed
and disjoint blocks. The earliest armed block completely determines
the first reporting window. No later block can interfere with it.
-/
namespace Rule30.Marker.Slots
open Motion RightMemory
open FastReturn (alarm)

def rounds (n : Nat) := 2^n-1
def distance (n : Nat) := 6*rounds n+8
def near (n : Nat) := 54*rounds n+77
def far (n : Nat) := 70*rounds n+114
def deadline (n : Nat) := 70*rounds n+100

def armed (n : Nat) := FastReturn.seed (distance n) (rounds n) true

theorem origin (n : Nat) : FastReturn.origin (distance n) (rounds n)=0 := by
  unfold FastReturn.origin distance
  omega

theorem run_up (n : Nat) : Same (armed n) plain (-(near n:Int)) := by
  intro i hi
  rw [armed,FastReturn.seed,origin,plain,RightMemory.seed]
  by_cases left : i≤0
  · rw [if_pos left,if_pos left]
    have e := straight (FastReturn.rail ReturnMemory.destination (rounds n))
      (distance n) (0-i).toNat (by unfold near distance at *;omega)
    rw [Int.zero_sub] at e
    rw [Int.zero_sub]
    exact e
  rw [if_neg left,if_neg left,Int.sub_zero,Int.zero_add]
  split
  · rfl
  unfold RightMemory.payload
  symm
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show 4525<2^13 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem rings (n : Nat) : alarm.fires (run (armed n) (deadline n)) := by
  have e := (FastReturn.launch (distance n) (rounds n) true).handoff
  have g := (e.reports (10*rounds n)).mpr ⟨Nat.le_refl _,by simp,rfl⟩
  rw [←run_add,show FastReturn.delay (distance n)+10*rounds n=deadline n by
    unfold FastReturn.delay distance deadline;omega] at g
  exact g

theorem disjoint {n m : Nat} (lt : n<m) : far n<near m := by
  have e := Nat.pow_le_pow_right (by decide : 0<2) lt
  rw [Nat.pow_succ] at e
  have p := Nat.two_pow_pos n
  unfold far near rounds
  omega

theorem ordered (n : Nat) : near n≤far n := by unfold near far;omega

theorem lower (n : Nat) : n≤near n := by
  have := Nat.lt_two_pow_self (n:=n)
  unfold near rounds
  omega

def edit (s : Nat → Bool) (i : Int) :=
  (List.range ((-i).toNat+1)).any fun n => s n &&
    decide (↑(near n)≤ -i ∧ -i≤↑(far n) ∧ armed n i≠plain i)

def track (s : Nat → Bool) : Row := fun i => plain i ^^ edit s i

def First (s : Nat → Bool) (n : Nat) := s n=true ∧ ∀ k<n, s k=false

variable {s : Nat → Bool} {n : Nat} {i : Int}

theorem differs : track s i≠plain i ↔
    ∃ k, s k=true ∧ ↑(near k)≤ -i ∧ -i≤↑(far k) ∧ armed k i≠plain i := by
  have e : ∀ a b : Bool, (a ^^ b)≠a ↔ b=true := by decide
  rw [track,e,edit,List.any_eq_true]
  simp only [List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨k,h⟩
  rintro ⟨k,h,lo,hi,d⟩
  have := lower k
  exact ⟨k,by omega,h,lo,hi,d⟩

theorem First.before (h : First s n) : Same (track s) plain (-(near n:Int)) := by
  intro i hi
  apply Classical.byContradiction; intro d
  obtain ⟨k,on,lo,_,_⟩ := differs.mp d
  by_cases lt : k<n
  · rw [h.2 k lt] at on
    contradiction
  by_cases eq : k=n
  · subst k;omega
  have := disjoint (show n<k by omega)
  have := ordered n
  omega

theorem First.band (h : First s n) : Same (track s) (armed n) (-(far n:Int)-1) := by
  intro i hi
  by_cases later : -(near n:Int)<i
  · rw [h.before _ later,run_up n _ later]
  by_cases eq : armed n i=plain i
  · rw [eq]
    apply Classical.byContradiction; intro d
    obtain ⟨k,on,lo,_,diff⟩ := differs.mp d
    by_cases lt : k<n
    · rw [h.2 k lt] at on
      contradiction
    by_cases same : k=n
    · subst k;contradiction
    have := disjoint (show n<k by omega)
    omega
  have ne : track s i≠plain i := differs.mpr ⟨n,h.1,by omega,by omega,eq⟩
  exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ ne eq

private theorem same_alarm {x y : Row} {j : Int} (a : Same x y j) (hj : j< -14) :
    alarm.fires x ↔ alarm.fires y := by
  unfold Detector.fires
  apply forall_congr'
  intro k
  rw [a _ (by change j< -14+(k.val:Int);omega)]

theorem First.window (h : First s n) :
    alarm.fires (run (track s) (deadline n)) ∧
    ∀ t : Nat, t+14<near n → ¬alarm.fires (run (track s) t) := by
  constructor
  · rw [same_alarm (h.band.later _) (by unfold far deadline;omega)]
    exact rings n
  intro t ht
  rw [same_alarm (h.before.later _) (by omega)]
  exact plain_silent _

theorem earliest (s : Nat → Bool) (a : ∃ n, s n=true) : ∃ n, First s n := by
  obtain ⟨n,h⟩ := a
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prior : ∃ k<n, s k=true
    · obtain ⟨k,lt,e⟩ := prior
      exact ih k lt e
    refine ⟨n,h,?_⟩
    intro k hk
    exact Bool.eq_false_iff.mpr (fun eq => prior ⟨k,hk,eq⟩)

theorem detects (s : Nat → Bool) :
    alarm.eventually (track s) ↔ ∃ n, s n=true := by
  constructor
  · rintro ⟨t,fire⟩
    apply Classical.byContradiction; intro never
    have e : track s=plain := by
      funext i
      apply Classical.byContradiction; intro d
      obtain ⟨k,h,_⟩ := differs.mp d
      exact never ⟨k,h⟩
    rw [e] at fire
    exact plain_silent t fire
  intro a
  obtain ⟨k,h⟩ := earliest s a
  exact ⟨deadline k,h.window.1⟩

end Rule30.Marker.Slots
