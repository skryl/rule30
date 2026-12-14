import Rule30.TappedMuxCore

namespace Rule30.Ruler.Tapped.Six.Route
open CoupledCPU CoupledCPU.Interleave

/-- The executing source machine. All four bits are ordinary sites. -/
def lower (x : Row) : State := ((x (-4),x (-8)),(x (-6),x (-10)))
def lowerBits (a : Nat) : State :=
  ((a.testBit 16,a.testBit 12),(a.testBit 14,a.testBit 10))

theorem low {x : Row} {a : Nat} (h : Strip x a) : lower x=lowerBits a := by
  rw [lowerBits,h.body 16 (by decide),h.body 12 (by decide),
      h.body 14 (by decide),h.body 10 (by decide)];rfl

def first (k : Nat) := 350340+393216*k
def before (k : Nat) (b : Bool) := first k + if b then 0 else 12288
def writeTime (k : Nat) (b : Bool) := before k b + 1536
def pre (k : Nat) (b : Bool) := frame seed (before k b)
def issued (k : Nat) (b : Bool) := frame seed (writeTime k b)
def input (b : Bool) := if b then 0xfbf2dc0845 else 0xfbf2dc0e58
def lowOp : Op := 0x231

theorem open_at (k : Nat) : Strip (pre k true) (input true) := by
  have p := Six.states 0 false (16*k+14)
  rw [slot,show (16*k+14)%16=14 by omega] at p
  have h : Strip (frame seed (348324+393216*k)) 0xfbf11eca6f := by
    change Strip (frame (frame (frame seed 36) 4224) (24576*(16*k+14))) _ at p
    rw [← add,← add,show 36+(4224+24576*(16*k+14))=348324+393216*k by omega] at p
    exact p
  rw [pre,show before k true=348324+393216*k+12*168 by
    unfold before first;simp;omega,add]
  exact h.later (n:=168) (by decide +kernel)

theorem emission (k : Nat) (b : Bool) : issued k b = frame (pre k b) 1536 := by
  rw [issued,writeTime,add];rfl

theorem lowStep (b : Bool) :
    lowerBits (input b) = pair 0 (if b then 0 else 2) ∧
    lowerBits (data (slot b 0)) = pair 3 (if b then 3 else 1) ∧
    lowerBits (data (slot b 0)) = Interleave.next lowOp (lowerBits (input b)) := by
  decide +revert +kernel

theorem enter {k : Nat} {b : Bool} (h : Strip (pre k b) (input b)) :
    Ready (issued k b) b := by
  rw [emission,Ready]
  cases b <;> exact h.later (n:=128) (by decide +kernel)

theorem zero_branch (x y : Register) :
    let z := Interleave.next lowOp (x,y)
    value x=0 → value z.2=(value y+3)%4 := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩;decide +revert +kernel


private def source : Nat → Nat
  | 0 => 0xfbf2dc0845
  | 1 => 0xfbf2ddd515
  | 2 => 0xfbf2dc7c11
  | 3 => 0xfbf2dd9e42
  | 4 => 0xfbf2dc1a5f
  | 5 => 0xfbf2ddcb93
  | 6 => 0xfbf2dc6129
  | 7 => 0xfbf2dd8aa1
  | 8 => 0xfbf2dc0e58
  | 9 => 0xfbf2ddd115
  | 10 => 0xfbf2dc7826
  | 11 => 0xfbf2dd98e3
  | 12 => 0xfbf2dc1d84
  | 13 => 0xfbf2ddcfac
  | 14 => 0xfbf2dc678d
  | 15 => 0xfbf2dd8d37
  | _ => 0xfbf2dc0924

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem verified :
    Batch.evaluate 16 (Batch.ribbon 16 source) 128 =
      Batch.ribbon 16 (fun i => source (i+1)) := by decide +kernel

private theorem cycle (k n : Nat) (h : n≤16) :
    Strip (frame (pre k true) (1536*n)) (source n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,origin]
    exact open_at k
  | succ n ih =>
    have f := verified
    rw [Batch.evaluate_eq] at f
    rw [Nat.mul_succ,add]
    exact Batch.sound (L:=16) (j:=n) (n:=128) (f:=source) (g:=fun i => source (i+1))
      (by omega) (ih (by omega)) f

theorem prepared (k : Nat) (b : Bool) : Strip (pre k b) (input b) := by
  cases b
  · have p := cycle k 8 (by decide)
    rw [pre,← add,show before k true+1536*8=before k false by simp [before]] at p
    exact p
  exact open_at k

theorem launched (k : Nat) (b : Bool) : Ready (issued k b) b :=
  enter (prepared k b)

private theorem period (k : Nat) :
    ∀ j ≥ -10, frame (pre k true) (1536*16) j=pre k true j := by
  have a := cycle k 16 (by decide)
  have b := open_at k
  have bits : ∀ j : Fin 30, (source 16).testBit (10+j.val)=
      (input true).testBit (10+j.val) := by decide +kernel
  intro j hj
  by_cases hi : 20≤j
  · rw [a.tail _ hi,b.tail _ hi]
  let n : Fin 30 := ⟨(j+10).toNat,by omega⟩
  have v := bits n
  have lt : 10+n.val<40 := by omega
  rw [a.body _ lt,b.body _ lt,show -20+↑(10+n.val)=j by unfold n;dsimp only;omega] at v
  exact v

theorem lower_exec (k n : Nat) :
    lower (frame (pre k true) (1536*n)) = pace lowOp (pair 0 0) n := by
  have a : ∀ i : Fin 17, lowerBits (source i.val) = pace lowOp (pair 0 0) i.val := by
    decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases le : n≤16
    · rw [low (cycle k n le)]
      exact a ⟨n,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ m, n=16+m := ⟨n-16,by omega⟩
    have h := ih m (by omega)
    have p := same (period k) (1536*m)
    rw [Nat.mul_add,add,pace_add,show pace lowOp (pair 0 0) 16=pair 0 0 by decide +kernel,
      ← h]
    unfold lower
    rw [p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide)]

theorem generated (k : Nat) (b : Bool) :
    let x := pre k b
    let y := frame x 1536
    lower x=pair 0 (if b then 0 else 2) ∧
    lower y=Interleave.next lowOp (lower x) ∧
    lower y=pair 3 (if b then 3 else 1) ∧
    y (-10)= !x (-10) ∧ y (-10)=b ∧ Ready y b := by
  have p := low (prepared k b)
  have r := launched k b
  have q := low r
  obtain ⟨x,y,z⟩ := lowStep b
  dsimp only
  rw [← emission,p,q]
  refine ⟨x,z,y,?_,r.source,r⟩
  have u := (prepared k b).body 10 (by decide)
  rw [r.source]
  cases b
  · change false= !pre k false (-20+↑(10:Nat))
    rw [← u];rfl
  change true= !pre k true (-20+↑(10:Nat))
  rw [← u];rfl

end Rule30.Ruler.Tapped.Six.Route
