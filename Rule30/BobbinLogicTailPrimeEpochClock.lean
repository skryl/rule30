import Rule30.BobbinLogicTailPrimeEpochDecode

/-!
At a fixed entrance the 24-tick carrier acts on an independent cell.
The cell toggles on each complete period. The final marker uses the
same physical cell to add the earlier low bit. Its output is the parity
of the two low bits, up to one freely chosen initial bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

variable {x y s : Tape} {n i j k : Nat} {a b : Trace}

theorem atStart (h : Future x n a) :
    steps x a.length n=fillTrace a.reverse (drop x n) 0 := by
  change drop (steps x a.length) n 0=_
  rw [Repeat.before,show trace _ _ _=_ from h]

theorem edit {c : Bool} (hn : 2≤n) (h : Future x n a)
    (e : ∀j<n, y j=x j) (v : y n=c) :
    steps y a.length n=fillTrace a.reverse (fun _ => c) 0 := by
  have p : ∀j<1,drop y n j=(fun _ => c) j := by
    intro j hj
    rw [show j=0 by omega]
    exact v
  rw [atStart (Race.Guard.agree hn h (fun j hj => (e j hj).symm)),fillLocalMany p _ 0 (by decide)]

namespace Half
variable {b : Bool}

theorem beat (h : Future x n clock) : steps x 24 n=(!x n) := by
  have q : steps x 24 n=fillTrace clock.reverse (drop x n) 0 := atStart h
  have p : ∀j<1,drop x n j=(fun _ => x n) j := by
    intro j hj
    rw [show j=0 by omega]
    rfl
  rw [q,fillLocalMany p _ 0 (by decide)]
  cases x n <;> decide +kernel

theorem toggle (h : Future x n (line clock i a)) :
    steps x (24*i) n=(x n ^^ decide (i%2=1)) := by
  induction i generalizing x with
  | zero => simp [steps]
  | succ i ih =>
    rw [succ] at h
    obtain ⟨u,v⟩ := divide h
    change Future (steps x 24) _ _ at v
    rw [show 24*(i+1)=24+24*i by omega,steps_add,ih v,beat u]
    by_cases a : i%2=1
    · simp [a,show ¬(i+1)%2=1 by omega]
    · simp [a,show (i+1)%2=1 by omega]

theorem add (h : Future x n (tail b)) : steps x 8 n=(x n ^^ b) := by
  have d : tail b=(tail b).take 8++(tail b).drop 8 := (List.take_append_drop _ _).symm
  rw [d] at h
  have p : ∀j<1,drop x n j=(fun _ => x n) j := by
    intro j hj
    rw [show j=0 by omega]
    rfl
  have z := atStart (divide h).1
  rw [fillLocalMany p _ 0 (by decide),show ((tail b).take 8).length=8 by cases b <;> rfl] at z
  rw [z]
  cases b <;> cases x n <;> decide +kernel

/-- The stored cell itself is causal. Keeping all earlier rays and replacing
the cell at the contact time forces the corresponding new sum. -/
theorem control (hn : 2≤n) (h : Future x n (line clock i (tail b)))
    (v : ∀j<n, y j=steps x (24*i) j) : steps y 8 n=(y n ^^ b) := by
  have u : Future (steps x (24*i)) n (tail b) := release h
  exact add (Race.Guard.agree hn u (fun j hj => (v j hj).symm))

theorem read (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) :
    steps x (7+24*i) (n+14)=(s 0 ^^ decide (i%2=1)) ∧
    steps x (7+24*i+8) (n+14)=((s 0 ^^ decide (i%2=1)) ^^ b) := by
  obtain ⟨h,p⟩ := run hn q d
  have u : Future (steps (steps x 7) (24*i)) (n+14) (tail b) := release h
  have e : steps x 7 (n+14)=s 0 := congrFun p 0
  rw [steps_add x (7+24*i),steps_add x 7,add u,toggle h,e]
  exact ⟨rfl,rfl⟩

end Half
end Field.Pair.Prime.Epoch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
