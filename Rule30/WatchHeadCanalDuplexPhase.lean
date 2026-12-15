import Rule30.WatchHeadCanalDuplexSequence

/-! A genuine high decoy on a live negative. The phase for a high
first neutral flag presents a high at both ranks, even though
one admits no nonempty parse. The alignment reads lengths and the first neutral flag. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
set_option maxRecDepth 4500

def mode (xs : Bits) := xs.headD false
def probe (p n r : Nat) :=
  (seed program).row (r+rank p n) ((seed program).tap (address p n+1))
def halfStep (n : Nat) := 2^(Ratio.address n-84*(n+1)-4)
def start (p n : Nat) :=
  (seed program).align (address p n+1) (rank p n) (2*gap p n) (halfStep n) false
def both (p n : Nat) :=
  let e := start p n
  if probe p n (e+gap p n) then e else e+gap p n+2^(address p n+1)
def offset (p n : Nat) (c : Bool) :=
  if c then both p n else shift p n
def reference (xs : Bits) (n : Nat) := Focus.age (seed program) (offset xs.length n (mode xs))

variable (p n : Nat)

theorem double : 2*halfStep n=stride n := by
  have := (Ratio.lower n).2
  rw [halfStep,stride,show Ratio.address n-84*(n+1)-3=
      Ratio.address n-84*(n+1)-4+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem ends : probe p n (start p n)=true ∧ probe p n (start p n+2*gap p n)=false := by
  have h : (2*gap p n)*halfStep n=2^(address p n+1)*Tide.count n := by
    rw [Nat.mul_comm 2,Nat.mul_assoc,double,strideEq]
  exact (seed program).pair _ (rank p n) _ _ _ false h (odd n)

theorem anti (i : Nat) : probe p n (i+2^(address p n+1))=(!probe p n i) := by
  rw [probe,probe,Nat.add_right_comm]
  exact Bool.eq_not_of_ne ((seed program).front ..).1

theorem high : probe p n (both p n)=true ∧ probe p n (both p n+gap p n)=true := by
  obtain ⟨u,v⟩ := ends p n
  unfold both
  dsimp only
  split
  · exact ⟨u,by assumption⟩
  rename_i e
  rw [anti,show start p n+gap p n+2^(address p n+1)+gap p n=
      start p n+2*gap p n+2^(address p n+1) by omega,anti,v]
  rw [Bool.eq_false_iff.mpr e]; exact ⟨rfl,rfl⟩

theorem paired (c : Bool) :
    probe p n (offset p n c)=true ∧ probe p n (offset p n c+gap p n)=c := by
  unfold offset
  cases c
  · exact (seed program).pair _ (rank p n) _ _ _ false (strideEq p n) (odd n)
  · simp only [if_true]; exact high p n

theorem probeValue (xs : Bits) (n : Nat) (b : Bool) :
    let q := reference xs n
    q.row (entry xs n b+age xs n) (q.tap (address xs.length n+1))=(b || mode xs) := by
  dsimp only [reference]
  rw [Focus.aged,Focus.location]
  cases b
  · rw [difference,show offset xs.length n (mode xs)+(entry xs n true+gap xs.length n+age xs n)=
       offset xs.length n (mode xs)+gap xs.length n+(entry xs n true+age xs n) by omega,arrival]
    exact (paired xs.length n (mode xs)).2
  rw [arrival]
  exact (paired xs.length n (mode xs)).1

end Rule30.SparseTag.Tide.Duplex.Challenge
