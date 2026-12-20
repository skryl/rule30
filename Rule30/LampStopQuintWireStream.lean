import Rule30.LampStopQuintWireLocal

/-!
An infinite sequence of jobs can be installed on one initial row.
Every site needs only finitely many source jobs. The live register
generates its next instruction at every step. The entire remaining
trajectory also has an exact law after a single command overwrite.
-/
namespace Rule30.LampStop.Quint.Wire.Stream
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Feed := Nat → Job
def build (f : Feed) (n : Nat) (j : Int) : Nat → Row
  | 0 => fun _ => false
  | k+1 => install j (f n) (build f (n+1) (j-208) k)
def stock (f : Feed) (n : Nat) (j : Int) : Row := fun i =>
  build f n j ((j-13-i).toNat/730+1) i
def prepared (f : Feed) (n : Nat) (j : Int) (b : Bool) :=
  face j (branch b) (stock f n j)
def start (f : Feed) (b : Bool) := prepared f 0 0 b
def Ready (x : Row) (f : Feed) (n : Nat) (j : Int) (b : Bool) :=
  Fits x j (prepared f n j b)

def value (f : Feed) (n : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => (f (n+k)).result (value f n b k)

variable {x : Row} {f g : Feed} {j i : Int} {b : Bool} {n m : Nat}

theorem agree (f : Feed) (n : Nat) (j : Int) (r s : Nat) (i : Int)
    (l : i<j-13) (a : j-13≤i+730*↑r) (c : j-13≤i+730*↑s) :
    build f n j r i=build f n j s i := by
  induction r generalizing n j s i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [build,build]
      have e := localize (j:=j) (i:=i) (c:=0) (x:=build f (n+1) (j-208) r)
        (y:=build f (n+1) (j-208) s) (f n) (by
          intro t u v
          rw [Int.add_zero]
          exact ih _ _ _ _ v (by omega) (by omega))
      simpa only [Int.add_zero] using e

theorem same (h : ∀k,f (n+k)=g (m+k)) (j c i : Int) :
    stock f n j i=stock g m (j+c) (i+c) := by
  have z (r : Nat) : build f n j r i=build g m (j+c) r (i+c) := by
    induction r generalizing n m i j with
    | zero => rfl
    | succ r ih =>
      rw [build,build,show f n=g m from h 0,show j+c-208=j-208+c by omega]
      apply localize
      intro t _ _
      apply ih
      intro k
      rw [show n+1+k=n+(k+1) by omega,show m+1+k=m+(k+1) by omega,h]
  rw [stock,stock,show j+c-13-(i+c)=j-13-i by omega,z]

theorem layer (h : Ready x f n j b) :
    Fits x j (face j (branch b) (install j (f n) (stock f (n+1) (j-208)))) := by
  intro i l
  rw [h _ l,prepared,face,face]
  split
  · rename_i p
    rw [stock,build]
    have e := localize (j:=j) (i:=i) (c:=0)
      (x:=build f (n+1) (j-208) ((j-13-i).toNat/730))
      (y:=stock f (n+1) (j-208)) (f n) (by
        intro t u v
        rw [Int.add_zero,stock]
        exact agree _ _ _ _ _ _ v (by omega) (by omega))
    simpa only [Int.add_zero] using e
  rfl

theorem advance (h : Ready x f n j b) (k : Nat) :
    Ready (run x (522*k)) f (n+k) (j-208*↑k) (value f n b k) := by
  induction k with
  | zero => simpa [run,value] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,value,show j-208*↑(k+1:Nat)=j-208*↑k-208 by omega]
    exact (operate (layer ih)).2.1

theorem command (h : Ready x f n j b) (k : Nat) :
    run x (522*k) (j-208*↑k-4)=value f n b k ∧
    run x (522*k+42) (j-208*↑k-30)=(value f n b k ^^ (f (n+k)).operand) := by
  have a := layer (advance h k)
  rw [run_add]
  exact ⟨input a,(operate a).1⟩

theorem redirect (h : Ready x f n j b) (k : Nat) (d : Bool) :
    Ready (run (forced x j k d) 480) f (n+k+1) (j-208*↑k-208)
      (response (f (n+k)).table (value f n b k) d) := by
  rw [forced,run_add]
  exact (operate (layer (advance h k))).2.2 d

theorem begin (f : Feed) (b : Bool) : Ready (start f b) f 0 0 b := fun _ _ => rfl

theorem recurring (f : Feed) (b : Bool) (k : Nat) :
    run (start f b) (522*k) (-208*↑k-4)=value f 0 b k ∧
    run (start f b) (522*k+42) (-208*↑k-30)=(value f 0 b k ^^ (f k).operand) := by
  simpa using command (begin f b) k

end Rule30.LampStop.Quint.Wire.Stream
