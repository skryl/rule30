import Rule30.WatchDetour

/-!
A one-bit accumulator receives an arbitrary sequence of NAND operations
and tests. Each nonterminating instruction occupies exactly 100 ticks.
The right word can have arbitrary contents past its low register.
-/
namespace Rule30.Watched.Control.Store

inductive Instruction
  | nand (bit : Bool)
  | test
  | clear
  deriving DecidableEq, Repr

def packet : Instruction → List Nat
  | .nand true => List.replicate 25 3
  | .nand false => [91,3,3]
  | .test => [0,94,3]
  | .clear => [95,3]

def write : Instruction → Bool → Bool
  | .nand bit,q => !(q && bit)
  | .test,_ | .clear,_ => false

def exit : Instruction → Bool → Bool
  | .test,q => q
  | _,_ => false

structure Held (w : Nat) (q : Bool) : Prop where
  lock : Locked w
  value : w.testBit 0=q

variable {w : Nat} {q : Bool}

theorem Held.invert (h : Held w q) (n : Nat) :
    Held (word w (2*n+1)) (!q) := by
  refine ⟨h.lock.forever _,?_⟩
  rw [succ,(h.lock.forever _).change.2,parity h.lock,h.value]

theorem low {x : Nat} (h : x.testBit 0=false) : (x >>> 1) <<< 1=x := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_shiftLeft,h]
  | succ i => simp [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,show 1+i=i+1 by omega]

theorem clear_word (cs : List Nat) (x n : Nat) :
    let z := act 3 (high (n+54) x) >>> 1
    Held z false ∧ Gap (launch (3::cs) (high (n+54) x)) 4 (input cs z) := by
  rw [high_add]
  let y := high 54 (high n x)
  have c : y%4096=2730 := clean _
  have no : y.testBit 0=false := Match.same (n:=12) c 0 (by decide)
  let z := act 3 y
  have t : ∀ j : Fin 32,
      let u := act 3 (2730+4096*j.val)
      u.testBit 0=false ∧ (u >>> 1)%2^12∈zone ∧ u.testBit 1=false := by decide +kernel
  have a := t ⟨(y/4096)%32,by omega⟩
  change let u := act 3 (2730+4096*((y/4096)%32))
         u.testBit 0=false ∧ (u >>> 1)%2^12∈zone ∧ u.testBit 1=false at a
  rw [show 2730+4096*((y/4096)%32)=y%2^(13+3+1) by omega] at a
  have m := act_match 3 (initial y (13+3+1))
  have d : Match (z >>> 1) (act 3 (y%2^(13+3+1)) >>> 1) 12 := by
    intro i hi
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact m _ (by omega)
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold Locked
    rw [d.clip]
    exact a.2.1
  · rw [Nat.testBit_shiftRight]
    exact (m 1 (by decide)).trans a.2.2
  rw [input,low ((m 0 (by decide)).trans a.1)]
  exact jump (3::cs) y no

def update : Instruction → Nat → Nat
  | .nand true,w => word w 25
  | .nand false,w => next (act 3 (act 91 (w <<< 1)) >>> 1)
  | .clear,w => act 3 (act 95 (w <<< 1)) >>> 1
  | .test,w => act 3 (act 94 (tick false (w <<< 1))) >>> 1

theorem apply_instruction (o : Instruction) (cs : List Nat) (h : Held w q) (go : exit o q=false) :
    let z := update o w
    Held z (write o q) ∧ Gap (input (packet o++cs) w) 100 (input cs z) := by
  have first (c : List Nat) := jump c (w <<< 1) (by simp [Nat.testBit_shiftLeft])
  let x := tick false (w <<< 1)
  cases o with
  | nand b =>
    cases b with
    | true => exact ⟨by simpa [write,update] using h.invert 12,loop cs (h.lock.live 25)⟩
    | false =>
      obtain ⟨k,p⟩ := clear_word (3::cs) x 37
      refine ⟨?_,((first (91::3::3::cs)).trans p).trans (one_pass cs k.lock.stable.2.1)⟩
      simpa [write,update,act,x] using k.invert 0
  | clear =>
    obtain ⟨k,p⟩ := clear_word cs x 41
    exact ⟨k,(first (95::3::cs)).trans p⟩
  | test =>
    have b : x.testBit 0=false := by
      rw [show x=tick false (w <<< 1) from rfl,tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
      change q=false at go
      simp only [h.value,go]
      rfl
    obtain ⟨k,p⟩ := clear_word cs (tick false x) 40
    exact ⟨k,((first (0::94::3::cs)).trans (jump (94::3::cs) x b)).trans p⟩

theorem report (o : Instruction) (cs : List Nat) (h : Held w q) (go : exit o q=true) :
    First (input (packet o++cs) w) 1 := by
  cases o with
  | nand | clear => cases go
  | test =>
    apply (jump (0::94::3::cs) (w <<< 1) (by simp [Nat.testBit_shiftLeft])).report
    rw [gate]
    change (tick false (w <<< 1)).testBit 0=true
    rw [tick_zero,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
    change q=true at go
    simp only [h.value,go]
    rfl

end Rule30.Watched.Control.Store
