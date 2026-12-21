import Rule30.BobbinLogicTailPrimeEpochMemory

/-!
A fixed four-cell projection of the live register. The formulas recover
the low four binary digits of the original pulse count in little-endian
order. The formulas describe which data the raw cells retain.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

variable {s t : Tape} {n i j : Nat} {b c : Bool}

def Clear (s : Tape) := ∀j<4, s j=false

def phase (i : Nat) : Fin 8 := ⟨i%8,by omega⟩

/-- The register just before contact. -/
def word : Fin 8 → Nat
  | 0 => 0
  | 1 => 13
  | 2 => 10
  | 3 => 7
  | 4 => 8
  | 5 => 5
  | 6 => 2
  | _ => 15

def decode (s : Tape) :=
  (s 0 ^^ s 1 ^^ s 2, s 1 ^^ s 2, !s 2, s 3 ^^ s 1 ^^ s 2)

def value (u : Fin 8) (b : Bool) :=
  (b, u.val.testBit 0, u.val.testBit 1, u.val.testBit 2)

private theorem visit : ∀u : Fin 8, ∀j : Fin 4,
    fillTrace clock.reverse (word u).testBit j.val=(word (u+1)).testBit j.val := by
  decide +kernel

theorem counter (e : Clear s) (i : Nat) :
    ∀j<4,age i s j=(word (phase i)).testBit j := by
  induction i with
  | zero =>
    intro j hj
    change s j=(0:Nat).testBit j
    rw [e _ hj];simp
  | succ i ih =>
    intro j hj
    rw [step,fillLocalMany ih _ j hj,show phase (i+1)=phase i+1 by
      apply Fin.ext
      change (i+1)%8=(i%8+1)%8
      omega]
    exact visit _ ⟨j,hj⟩

private theorem small : ∀u : Fin 8, ∀b : Bool,
    decode (fillTrace (front b).reverse (word u).testBit)=value u b := by
  decide +kernel

theorem decode_same {u v : Tape} (e : ∀j<4,u j=v j) : decode u=decode v := by
  rw [decode,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  rfl

theorem released (e : Clear s) (i : Nat) (b : Bool) :
    decode (stored i b s)=value (phase i) b := by
  exact (decode_same (fillLocalMany (counter e i) _)).trans (small _ _)

theorem distinguishes (e : Clear s) (f : Clear t)
    (h : ∀r<4,stored i b s r=stored j c t r) : i%8=j%8 ∧ b=c := by
  have p := decode_same h
  rw [released e,released f] at p
  have g : ∀u v : Fin 8, ∀b c : Bool, value u b=value v c → u.val=v.val ∧ b=c := by
    decide +kernel
  exact g _ _ _ _ p

/-- Reading the extra low digit preserves all distinctions already present
in the rest of the register, even if the two initial continuations differ. -/
theorem retained (e : Clear s) (f : Clear t) (l : 4≤n) :
    (∀r<n,stored i b s r=stored j c t r) ↔
      b=c ∧ ∀r<n,age i s r=age j t r := by
  constructor
  · intro h
    obtain ⟨_,rfl⟩ := distinguishes e f (fun r hr => h r (by omega))
    refine ⟨rfl,?_⟩
    have a := Zero.Cycle.undo h (front b).reverse
    rwa [stored,stored,Repeat.unpacked,Repeat.unpacked] at a
  rintro ⟨rfl,h⟩
  exact fillLocalMany h _

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
