import Rule30.DyadicPatch

/-!
The uncut reference trajectory already contains all the computations.
Restricting launches to multiples of nineteen preserves the phase
of the 76-site stock. Each selected state is again a finite patch
with the original two backgrounds and still executes the infinite
16-tick switch chain.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

def Cycle.sparse (c : Cycle) : Cycle where
  read := fun m => c.read (19*m)
  turn := by
    intro m i
    rw [show 19*(m+2^i)=19*m+2^i+2^(i+1)*9 by rw [Nat.pow_succ];omega,
        c.periodic _ (i+1) 9 _ (by omega),c.turn]
  prior := by
    intro m i
    rw [show 19*(m+2^i)=19*m+2^i*19 by omega]
    exact c.periodic _ _ _

def phase (n : Nat) (x : Bool) (y z : Bits) :=
  reference.words.sparse.dial (raw x y z) (2*n+1)

def issue (n : Nat) (x : Bool) (y z : Bits) (k : Nat) :=
  phase n x y z+2^(2*n+1)*k

def source (q : Nat) := reference.state (19*q)

theorem launch_bound (n : Nat) (x : Bool) (y z : Bits) : phase n x y z<2^(2*n+1) :=
  reference.words.sparse.small _ _

theorem launches (n : Nat) (x : Bool) (y z : Bits) (k : Nat) :
    reference.Runs (19*issue n x y z k) n x y z := by
  intro j hj
  exact (reference.words.sparse.periodic (phase n x y z) (2*n+1) k j hj).trans
    (reference.words.sparse.sees _ _ j hj)

theorem fixed (q : Nat) :
    (∀ j>0, source q j=false) ∧ Ground.EqualTo (source q) Switch.stock (-80-608*q) := by
  have h : Ground.EqualTo reference.seed Switch.stock (-80) := by
    simpa [reference,machine] using (Switch.support [] true).2
  refine ⟨Mini.Contact.quiet (Switch.blank _ _) _ ,?_⟩
  intro i hi
  change right reference.seed (16*(19*q)) i=_
  have a : right reference.seed (16*(19*q)) i=right Switch.stock (16*(19*q)) i :=
    Spatial.cone (fun _ _ => h _ (by omega))
  rw [a,Switch.rotated]
  exact Switch.shifted (by omega)

theorem raw_output (n : Nat) (x : Bool) (y z : Bits) (k i : Nat) (le : i≤n) :
    right (source (issue n x y z k)) (16*start i) (reference.loc (2*i))=compute x y z i := by
  have a := (launches n x y z k).values i le
  rw [Tower.first,Tower.atGate,← Tower.step] at a
  exact a

theorem keep_running (q t : Nat) :
    Switch.Effect (right (source q) (16*t)) (Switch.ray (19*q+t))
      Switch.idle true := by
  have h := concurrent [] true (19*q+t)
  have a := Switch.stable (p:=Switch.pad []) (n:=0) (by exact Switch.padded []) true (19*q+t)
  rw [Nat.zero_add,Switch.eval] at a
  rw [a,← Tower.step,show Switch.pad [] (19*q+t)=Switch.idle from
    Switch.padded [] _ (by simp)] at h
  exact h

end Rule30.Dyadic
