import Rule30.BobbinLogicTailPrimeEpochClock

/-!
The two consecutive cells after Half are a modulo-four counter.
Every full period increments it. On release the low input digit
controls a gate on its two live bits, then selects a translation
or reflection of the same register. The proofs use no constraint
on the cells following the pair.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

variable {x y s : Tape} {n i j k : Nat} {a : Trace} {b : Bool}

/-- Low bit first as the ray number increases. -/
def pair (l h : Bool) : Fin 4 := if h then (if l then 3 else 2) else (if l then 1 else 0)
def read2 (x : Tape) (n : Nat) := pair (x n) (x (n+1))
def code (i : Nat) : Fin 4 := ⟨i%4,by omega⟩
def low (z : Fin 4) := z.val.testBit 0
def high (z : Fin 4) := z.val.testBit 1
def gate (z : Fin 4) (b : Bool) := pair (!low z) (high z ^^ (low z && !b))
def write (z : Fin 4) (b : Bool) : Fin 4 := if b then 2-z else z+1

private def evolve (u : Trace) (z : Fin 4) := read2 (fillTrace u.reverse z.val.testBit) 0

private theorem command (q : Future x n a) :
    read2 (steps x a.length) n=evolve a (read2 x n) := by
  have e : ∀j<2, drop x n j=(read2 x n).val.testBit j := by
    intro j hj
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;>
      simp only [read2,drop,Nat.add_zero] <;> cases x n <;> cases x (n+1) <;> rfl
  change read2 (drop (steps x a.length) n) 0=_
  rw [Repeat.before,show trace _ _ _=_ from q,read2,fillLocalMany e _ 0 (by decide),
    fillLocalMany e _ (0+1) (by decide)]
  rfl

theorem inc (q : Future x n clock) : read2 (steps x 24) n=read2 x n+1 := by
  have h : ∀z, evolve clock z=z+1 := by decide +kernel
  exact (command q).trans (h _)

theorem count (q : Future x n (line clock i a)) :
    read2 (steps x (24*i)) n=read2 x n+code i := by
  induction i generalizing x with
  | zero => exact (show ∀z : Fin 4,z=z+code 0 by decide) _
  | succ i ih =>
    rw [Epoch.succ] at q
    obtain ⟨u,v⟩ := divide q
    change Future (steps x 24) _ _ at v
    rw [show 24*(i+1)=24+24*i by omega,steps_add,ih v,inc u,show code (i+1)=code i+1 by
      apply Fin.ext
      change (i+1)%4=(i%4+1)%4
      omega]
    exact (show ∀y z : Fin 4,y+1+z=y+(z+1) by decide) _ _

theorem final (q : Future x n (tail b)) :
    read2 (steps x 9) n=gate (read2 x n) b ∧
    read2 (steps x 11) n=write (read2 x n) b := by
  have p (j : Nat) : Future x n ((tail b).take j) := by
    have h : Future x n ((tail b).take j++(tail b).drop j) := by
      rw [List.take_append_drop]
      exact q
    exact (divide h).1
  have t : ∀b z, evolve ((tail b).take 9) z=gate z b ∧
    evolve ((tail b).take 11) z=write z b := by decide +kernel
  have g := (command (p 9)).trans (t b _).1
  have h := (command (p 11)).trans (t b _).2
  rw [show ((tail b).take 9).length=9 by cases b <;> rfl] at g
  rw [show ((tail b).take 11).length=11 by cases b <;> rfl] at h
  exact ⟨g,h⟩

/-- The same transition holds after an independent change to either register
cell at the contact tick. The ordinary computation below has no edits. -/
theorem assign (hn : 2≤n) (q : Future x n (line clock i (tail b)))
    (v : ∀j<n, y j=steps x (24*i) j) :
    read2 (steps y 9) n=gate (read2 y n) b ∧
    read2 (steps y 11) n=write (read2 y n) b := by
  have u : Future (steps x (24*i)) n (tail b) := release q
  exact final (Race.Guard.agree hn u (fun j hj => (v j hj).symm))

theorem update (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) :
    let z := read2 s 0+code i
    read2 (steps x (7+24*i)) (n+14)=z ∧
    read2 (steps x (7+24*i+9)) (n+14)=gate z b ∧
    read2 (steps x (7+24*i+11)) (n+14)=write z b := by
  obtain ⟨h,p⟩ := run hn q d
  have u : Future (steps (steps x 7) (24*i)) (n+14) (tail b) := release h
  have e : read2 (steps x 7) (n+14)=read2 s 0 := congrArg (read2 · 0) p
  dsimp only
  rw [steps_add x (7+24*i) 9,steps_add x (7+24*i) 11,steps_add x 7,
    (final u).1,(final u).2,count h,e]
  exact ⟨rfl,rfl,rfl⟩

end Field.Pair.Prime.Epoch.Half
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
