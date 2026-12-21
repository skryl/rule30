import Rule30.BobbinLogicTailPrimeEpochFirst

/-!
Interleaved visits. At each complete visit the very same contiguous
raw register contains the current odd number. The final visit can
subtract one by changing just the first raw cell. For a sufficiently
large prefix this stores the input count modulo any prescribed power
of two. Its width and location do not depend on the input count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {x y s : Tape} {n i j m p t : Nat} {b c : Bool}

/-- The regular transition uses the high branch. The two transitions
have identical first 23 incoming trits. -/
def advance (b : Bool) (s : Tape) :=
  fillTrace ((clock.drop 8)++front b).reverse s

theorem update (b : Bool) (i : Nat) (s : Tape) :
    advance b (stored i true s)=stored (i+1) b s := by
  rw [advance,stored,stored,List.reverse_append,fill_append,←fill_append (clock.drop 8).reverse (front true).reverse,←List.reverse_append,
    show front true++clock.drop 8=clock by rfl,step]

theorem actual (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) (hj : j<i) :
    let y := drop (steps x (7+(24*j+8))) (n+14)
    drop (steps x (7+(24*(j+1)+8))) (n+14)=advance (if j+1=i then b else true) y := by
  obtain ⟨v,e⟩ := program hn q d
  dsimp only
  rw [v _ hj,update]
  split
  · next p => rwa [p]
  · exact v _ (by omega)

theorem reduction (l : 0<p) (i : Nat) (b : Bool) :
    (2*i+b.toNat)%(2*p)=2*(i%p)+b.toNat := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by cases b <;> simp <;> omega :
        2*i+b.toNat<2*p)]
    rw [Nat.mod_eq_sub_mod (by omega : 2*i+b.toNat≥2*p),
      Nat.mod_eq_sub_mod (by omega : i≥p),show 2*i+b.toNat-2*p=2*(i-p)+b.toNat by omega]
    exact ih _ (by omega)

theorem classes (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧
      ∀i j b c, Same m (stored i b empty) (stored j c empty) ↔
        (2*i+b.toNat)%2^(k+5)=(2*j+c.toNat)%2^(k+5) := by
  obtain ⟨m,l,g,v⟩ := capacity k
  refine ⟨m,l,g,?_⟩
  intro i j b c
  have e : 0<2^(k+4) := Nat.pow_pos (by decide)
  rw [v,show 2^(k+5)=2*2^(k+4) by rw [Nat.pow_succ 2 (k+4),Nat.mul_comm],reduction e,reduction e]
  cases b <;> cases c <;> simp <;> omega

/-- Output sample at a terminal selected locally on this ray. -/
def sample (x : Tape) (n t : Nat) := drop (steps x (t+8)) n

theorem issued (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) (f : First x (n+14) t c) :
    sample x (n+14) t=stored i b s := by
  obtain ⟨rfl,rfl⟩ := (when hn q d).mp f
  rw [sample,Nat.add_assoc]
  exact (program hn q d).2

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
