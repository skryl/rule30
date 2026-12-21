import Rule30.GridRevisitMajorityHigherRepeat

/-!
One blank memory for every count. The generated leading bit is written successively until the first nonzero digit of the dyadic memory is met. This is a moving test relative to the marker arrival.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep
open Field.Crystal

variable {x : Tape} {n k a i j r : Nat} {b : Bool}

def beginAt (i : Nat) := 48*i+104
def sample (x : Tape) (n i j : Nat) := steps x (beginAt i+tick j) (ray n j)
def Quiet (x : Tape) (n i : Nat) (b : Bool) (l : Nat) :=
  ∀ j<l,sample x n i j=(!b)

theorem seed (hn : 2≤n) (u : live x n i b) (p : drop x n=load empty) :
    let y := steps x (beginAt i)
    y (n+11)=false ∧ y (n+12)=(!b) ∧ drop y (n+13)=Dial.cell source i :=
  ⟨(contact hn u p).1,(contact hn u p).2,transfer hn u p⟩

theorem next (hn : 2≤n) (u : live x n i b) (p : drop x n=load empty)
    (l : ∀ r<j,Dial.cell source i r=false) :
    sample x n i j=(Dial.cell source i j ^^ !b) := by
  obtain ⟨e,g,f⟩ := seed hn u p
  have c : Corridor (steps x (beginAt i)) (n+11) j (!b) := by
    refine ⟨g,?_,?_⟩
    · rw [e,g,Bool.or_false]
    · intro r hr
      exact (congrFun f r).trans (l _ hr)
  rw [sample,steps_add,←f]
  exact (cross c).1

theorem through (hn : 2≤n) (u : live x n (power k a) b) (p : drop x n=load empty) :
    Quiet x n (power k a) b (index k) ∧
    sample x n (power k a) (index k)=(odd a ^^ !b) := by
  constructor
  · intro j hj
    rw [next hn u p (fun r hr => quiet k a (Nat.lt_trans hr hj)),quiet k a hj]
    simp
  rw [next hn u p (fun _ l => quiet k a l),digit]

theorem split (i : Nat) (h : 0<i) : ∃ k a,i=power k (2*a+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i%2=1
    · exact ⟨0,i/2,by simp [power];omega⟩
    obtain ⟨k,a,l⟩ := ih (i/2) (by omega) (by omega)
    refine ⟨k+1,a,?_⟩
    rw [power,Nat.pow_succ',Nat.mul_assoc,←power,←l]
    omega

theorem divisibility (hn : 2≤n) (u : live x n i b) (p : drop x n=load empty) (k : Nat) :
    Quiet x n i b (index k) ↔ 2^k ∣ i := by
  constructor
  · intro q
    by_cases e : i=0
    · rw [e];simp
    obtain ⟨m,a,rfl⟩ := split i (by omega)
    by_cases f : k≤m
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 f) (Nat.dvd_mul_right _ _)
    have m' : index m<index k := Dial.monotone source (by omega)
    have c := q _ m'
    rw [(through hn u p).2,show odd (2*a+1)=true by simp [odd,Nat.add_mod]] at c
    cases b <;> contradiction
  · rintro ⟨a,rfl⟩
    exact (through hn u p).1

theorem zero (hn : 2≤n) (u : live x n i b) (p : drop x n=load empty) :
    (∀ j,sample x n i j=(!b)) ↔ i=0 := by
  constructor
  · intro h
    have d := (divisibility hn u p i).mp (fun j _ => h j)
    by_cases e : i=0
    · exact e
    have g := Nat.le_of_dvd (by omega : 0<i) d
    exact False.elim ((Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=i))) g)
  · intro f
    subst i
    intro j
    rw [next hn u p (fun _ _ => rfl)]
    simp [Dial.zero]

theorem first (hn : 2≤n) (u : live x n (power k (2*a+1)) b) (p : drop x n=load empty) :
    Quiet x n (power k (2*a+1)) b (index k) ∧
    sample x n (power k (2*a+1)) (index k)=b := by
  obtain ⟨e,q⟩ := through hn u p
  rw [show odd (2*a+1)=true by simp [odd,Nat.add_mod]] at q
  exact ⟨e,by simpa using q⟩

end Higher.Lever.Sweep

end Rule30.Grid.Revisit.Majority
