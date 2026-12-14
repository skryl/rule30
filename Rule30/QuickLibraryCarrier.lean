import Rule30.QuickLibraryMotion
import Rule30.QuickLibraryQueue
import Rule30.QuickLibraryAddress
import Rule30.QuickLibraryWrite

/-!
A stored value sets the address. After both alternatives have a zero
at their selected address, a new instruction uses the address and its
own operand to write NAND. The output cell is the physical input of
the next instruction. Each step moves the origin seven sites left.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail packed)
open FiniteDriver (Machine)

def nand (a b : Bool) := !a || !b

/-- Only for the separate one-cell comparison. -/
def put (z : Row) (k : Bool) : Row := fun i => if i=15 then k else z i

theorem unchanged {z : Row} {v : Bool} (h : z 15=v) : put z v=z := by
  funext i
  simp only [put]
  split
  · subst i;exact h.symm
  · rfl

private def replace (v k : Bool) (x : Nat) := if v=k then x else x ^^^ 2^14

private theorem atLatch {x : Nat} {v k : Bool} (h : Fits x (middle v k)) :
    x.testBit 14=k := by
  have u : ∀ v k : Bool, ∀ i : Fin (middle v k).count,
      ((middle v k).get i.val).testBit 14=k := by decide +kernel
  obtain ⟨i,e⟩ := h
  have a := u v k i
  rw [←e,show (middle v k).width=27 by cases v <;> cases k <;> rfl] at a
  simpa only [Nat.testBit_mod_two_pow,show decide (14<27)=true by decide,Bool.true_and] using a

private theorem change {x : Nat} {v : Bool} (h : Fits x (middle v v)) (k : Bool) :
    Fits (replace v k x) (middle v k) := by
  have u : ∀ v k : Bool, ∀ i : Fin (middle v v).count,
      i.val<(middle v k).count ∧
      replace v k ((middle v v).get i.val)=(middle v k).get i.val := by decide +kernel
  obtain ⟨i,e⟩ := h
  have p := u v k i
  refine ⟨⟨_,p.1⟩,?_⟩
  dsimp only
  rw [←p.2,←e,show (middle v k).width=27 by cases v <;> cases k <;> rfl,
    show (middle v v).width=27 by cases v <;> rfl]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : v=k
  · simp only [replace,l,↓reduceIte]
  simp only [replace,if_neg l,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : j<27
  · simp [a]
  simp [a,show 14≠j by omega,show j≠14 by omega]

private theorem changed {x : Nat} {v : Bool} (h : Fits x (middle v v)) (r : Rail) (k : Bool) :
    put (packed r x) k=packed r (replace v k x) := by
  funext i
  by_cases a : i=15
  · subst i
    exact (atLatch (change h k)).symm
  by_cases b : i≤0
  · simp [put,a,packed,b]
  rw [put,if_neg a,packed,if_neg b,packed,if_neg b,replace]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  simp [show (i-1).toNat≠14 by omega,show 14≠i.toNat-1 by omega]

theorem argument (b : Bool) (r : Rail) : (write b).machine.run r 10=b := by
  rw [write,Wire.of,Mixer.scan,local_rail r (fun _ => false) (writeCmd b) 0 39 10 (by decide)]
  exact (show ∀ b : Bool, Decade.rewind (fun _ => false) (writeCmd b) 0 39 10=b
    by decide +kernel) b

theorem moved {x : Nat} {v : Bool} (h : Fits x (slot false v)) :
    Fits (grow x) (slot true v) := by
  have table : ∀ v : Bool, ∀ i : Fin (slot false v).count,
      i.val<(slot true v).count ∧ grow ((slot false v).get i.val)=(slot true v).get i.val := by
    decide +kernel
  obtain ⟨i,e⟩ := h
  have p := table v i
  refine ⟨⟨_,p.1⟩,?_⟩
  dsimp only
  rw [←p.2,←e,show (slot false v).width=20 by cases v <;> rfl,
    show (slot true v).width=27 by cases v <;> rfl]
  unfold grow
  omega

def ready (z : Row) (r : Rail) (v : Bool) :=
  ∃ x, Fits x (slot true v) ∧ z=packed r x

theorem ready.site {z : Row} {r : Rail} {v : Bool} (h : ready z r v) :
    z 14=true ∧ z 17=v := by
  obtain ⟨x,h,rfl⟩ := h
  exact read h r

def rest (b : Bool) := second.machine.comp ((write b).machine.comp insert)
def command (b : Bool) := first.machine.comp (rest b)

structure Return (u : Row) (k b : Bool) : Prop where
  address : run u 39 14=(!k)
  blank : run u 39 (if k then 10 else 17)=false
  operand : run u 39 (-10)=b
  result : run u 78 10=nand k b

theorem back {x : Nat} {v k : Bool} (h : Fits x (middle v k)) (b : Bool) (r : Rail) :
    let u := packed ((rest b).run r) x
    Return u k b ∧ ready (here (run u 78) (-7)) r (nand k b) := by
  let tail := (write b).machine.run (insert.run r)
  obtain ⟨_,y,g,s⟩ := Address.proof v k tail h
  obtain ⟨_,j,p,e⟩ := Write.proof b (!k) (insert.run r) g
  have a := read g tail
  have w := read p (insert.run r)
  have t : run (packed tail y) 39=packed (insert.run r) j := e
  have f : run (packed ((rest b).run r) x) 39=packed tail y := by
    rw [rest,Machine.combine,Machine.combine]
    exact s
  have final : run (packed ((rest b).run r) x) 78=packed (insert.run r) j := by
    rw [show 78=39+39 by rfl,run_add,f,t]
  dsimp only
  refine ⟨⟨?_,?_,?_,?_⟩,grow j,moved p,?_⟩
  · rw [f];exact a.1
  · rw [f]
    cases k <;> exact a.2
  · rw [f];exact argument b _
  · rw [final];exact w.2
  rw [final,shift]

variable {z : Row} {r : Rail} {v b : Bool}

theorem latch (h : ready z ((command b).run r) v) :
    run z 12 15=v ∧ ∀ k,
      let u := put (run z 12) k
      Return u k b ∧ ready (here (run u 78) (-7)) r (nand k b) := by
  obtain ⟨x,g,rfl⟩ := h
  obtain ⟨_,y,p,s⟩ := Latch.proof v ((rest b).run r) g
  have f : run (packed ((command b).run r) x) 12=packed ((rest b).run r) y := by
    rw [command,Machine.combine];exact s
  rw [f]
  refine ⟨atLatch p,?_⟩
  intro k
  dsimp only
  rw [changed p]
  exact back (change p k) _ _

theorem cycle (h : ready z ((command b).run r) v) :
    run z 12 15=v ∧ Return (run z 12) v b ∧
    ready (here (run z 90) (-7)) r (nand v b) := by
  obtain ⟨a,f⟩ := latch h
  have t := f v
  dsimp only at t
  rw [unchanged a,←run_add] at t
  exact ⟨a,t⟩

end Rule30.Quick.Seven.Library.Carrier
