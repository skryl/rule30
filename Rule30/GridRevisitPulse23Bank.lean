import Rule30.GridRevisitPulse23Release

/-!
The release plate extends to an entire 372-ray word. After each pulse it
passes exactly the original clock, while flipping its own stored bit.
An arbitrary bank of independent bits therefore accepts a live count.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Bank

set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

abbrev Data := Nat → Bool

def word (b : Bool) : Nat := if b then
  0xc7987ad026a8b559aab0f21e98bf855e2aa21f593d9e42fc1aff8cce65b64250758db49c62955299a1a0f397ab20f
  else
  0xc7987ad026a8b559aab0f21e98bf855e2aa06bcb921aafc17c235492e9e10a2260069db3fe16f1a5f9fc91dd432df

def tile (b : Bool) := (word b).testBit
def store (a : Data) : Tape := fun i => tile (a (i/372)) (i%372)

theorem active (b : Bool) : walk clock (tile b) 372=clock := by
  cases b <;> decide +kernel

theorem invert (b : Bool) (i : Fin 372) :
    fillTrace clock (tile (!b)) i.val=tile b i.val := by
  have e : Repeat.manyBits clock (word (!b))%2^372=word b%2^372 := by
    cases b <;> decide +kernel
  have r := congrArg (fun z : Nat => z.testBit i.val) e
  simpa only [tile,Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using r

variable {x : Tape} {n j k : Nat} {a : Data} {b : Bool} {t : Trace}

theorem pulse (h : At x n (train clock t k)) (w : Window x n 372 (tile b)) :
    At x (n+372) (train clock [] k) ∧
    Window (passes x (23*k)) n 372 (tile (Release.bit b k)) := by
  induction k generalizing x b with
  | zero => cases b <;> exact ⟨rfl,w⟩
  | succ k ih =>
    obtain ⟨g,q⟩ := At.take (a:=clock) (b:=train clock t k) h
    have f : At x (n+372) clock := (w.sweep g).trans (active b)
    obtain ⟨u,v⟩ := ih q (w.cycle g (invert b))
    rw [Nat.mul_succ,Nat.add_comm (23*k),passes_add,Release.bit,TwentyThree.phase_succ]
    exact ⟨f.extend u,v⟩

theorem field (d : drop x n=store a) (i : Nat) :
    Window x (n+372*i) 372 (tile (a i)) := by
  intro r l
  rw [Nat.add_assoc]
  change drop x n (372*i+r)=_
  rw [d,store,show (372*i+r)/372=i by omega,show (372*i+r)%372=r by omega]

theorem first (d : drop x n=store a) : Window x n 13 (Release.plate (a 0)) := by
  have e : ∀b : Bool,∀i : Fin 13,tile b i.val=Release.plate b i.val := by decide +kernel
  intro i hi
  exact ((field d 0) i (by omega)).trans (e _ ⟨_,hi⟩)

theorem atCut (h : At x n (train clock t k)) (d : drop x n=store a) (i : Nat) :
    At x (n+372*i) (train clock [] k) := by
  induction i with
  | zero =>
    have z (q : Nat) : train clock t q=train clock [] q++t := by
      induction q with
      | zero => rfl
      | succ q ih => rw [Twin.train,Twin.train,ih,List.append_assoc]
    rw [z] at h
    exact (At.take h).1
  | succ i ih =>
    rw [show n+372*(i+1)=n+372*i+372 by omega]
    exact (pulse ih (field d i)).1

theorem transfer (h : At x n (train clock t k)) (d : drop x n=store a) :
    drop (passes x (23*k)) n=store (fun i => Release.bit (a i) k) := by
  funext i
  have w := (pulse (atCut h d (i/372)) (field d _)).2 (i%372) (by omega)
  rw [show n+372*(i/372)+i%372=n+i by omega] at w
  exact w

theorem update (h : Counts x n k) (d : drop x n=store a) :
    drop (passes x (23*k)) n=store (fun i => Release.bit (a i) k) := by
  obtain ⟨_,t⟩ := h
  exact transfer t d

theorem partialUpdate (h : Counts x n k) (d : drop x n=store a) (p : j≤k) :
    drop (passes x (23*j)) n=store (fun i => Release.bit (a i) j) := by
  obtain ⟨m,t⟩ := h
  have split (i q : Nat) :
      train clock (mark m) (i+q)=train clock (train clock (mark m) i) q := by
    induction q with
    | zero => rfl
    | succ q ih => rw [←Nat.add_assoc,Twin.train,Twin.train,ih]
  rw [←Nat.sub_add_cancel p,split] at t
  exact transfer t d

theorem pin (d : drop x n=store a) (i : Nat) : x (n+372*i+4)=(!a i) := by
  rw [field d i _ (by decide)]
  cases a i <;> rfl

theorem output (h : Counts x n k) (d : drop x n=store a) (i : Nat) :
    passes x (23*k) (n+372*i+4)=(!Release.bit (a i) k) :=
  pin (update h d) i

theorem arrival (h : Counts x n k) (d : drop x n=store a) (l : j≤k) :
    passes x (23*j+3) (n+12)=((j==k) && !Release.bit (a 0) j) :=
  Release.gate h (first d) l

end Bank

end Rule30.Grid.Revisit.Pulse23
