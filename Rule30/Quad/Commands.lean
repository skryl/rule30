import Rule30.Quad.Slice

/-!
A 22-cell register on the ordinary A and B tile language. The low
sixteen cells use the trit format. States 1 and 3 differ above it.
The same swap12 packet reads an ordinary trit and enters this format.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel

abbrev Q := Fin 4

inductive Op where
  | roll
  | turn
  | merge
  | flat
  | long
  | wait
  | skip
  | pad
  deriving DecidableEq, Repr

def state : Q → Nat
  | 0 => 0x2f9210
  | 1 => 0x278710
  | 2 => 0x3c9d36
  | 3 => 0x128710

def lower : Q → Weighted.Q
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1

def widen (q : Weighted.Q) : Q := ⟨q.val,by omega⟩

def act : Op → Q → Q
  | .turn, 0 => 0
  | .turn, 1 => 3
  | .turn, 2 => 1
  | .turn, 3 => 2
  | .merge, 0 => 0
  | .merge, 1 => 2
  | .merge, 2 => 3
  | .merge, 3 => 2
  | .pad, q => q
  | _, q => q + 3

/-- Measured in groups of twelve physical ticks. -/
def units (g : Op) (q : Q) : Nat :=
  match g with
  | .roll | .merge => 18
  | .turn => 31
  | .flat => 21
  | .long => 20
  | .wait => if q=0 then 22 else 21
  | .skip => if q=2 then 19 else 20
  | .pad => 1

def width : Op → Nat
  | .roll => 326
  | .turn => 548
  | .merge => 326
  | .flat => 386
  | .long => 362
  | .wait => 386
  | .skip => 362
  | .pad => 20

def code : Op → Nat
  | .roll => 0x7101c43f1c43f1c407101c40710fc7101c40710fc710fc710fc710fc710fc7101c40710fc710fc710
  | .turn => 0xfc710fc710fc7101c40710fc710fc7101c407101c407101c43f1c43f1c40710fc710fc7101c43f1c43f1c40710fc710fc710fc710fc710fc7101c40710fc710fc710fc710
  | .merge => trit.command 1
  | .flat => 0x7101c43f1c43f1c407101c40710fc7101c40710fc710fc710fc710fc710fc7101c40710fc710fc710fc710fc710fc710
  | .long => 0x7101c43f1c43f1c407101c407101c40710fc710fc710fc7101c40710fc710fc7101c407101c40710fc710fc710
  | .wait => 0x3f1c407101c43f1c43f1c407101c40710fc710fc710fc7101c40710fc710fc710fc710fc710fc7101c40710fc710fc710
  | .skip => 0x7101c43f1c43f1c407101c407101c40710fc7101c40710fc710fc7101c407101c40710fc710fc710fc710fc710
  | .pad => 0xfc710

private def schedules : Op → Nat × Nat × Nat × Nat
  | .roll => (0x360000000000043,0x100001000200000000,0x300000000000200001,0x70702000008)
  | .turn => (0x100000600000050000043,0x3020000000000000000030000300,0x3072003000040040000100000100001,0x3000200131100007072000000008)
  | .merge => (0x70002311000060720,0x40000006070000,0x200000000003000000,0x40000006070000)
  | .flat => (0x360000000000043,0x100001000200000000,0x300000000000200001,0x5000000070702000008)
  | .long => (0x10000000043,0xa0200009000000000000,0x20020300300a0200001,0x7072000008)
  | .wait => (0x700000000000000000043,0x2000000600,0x1,0x70700020000008)
  | .skip => (0x147000000000000043,0x9000000000000,0x200301000a0200001,0x7072000008)
  | .pad => (0x3,0x0,0x1,0x8)

private def schedule (g : Op) (q : Q) : Nat :=
  let f := schedules g
  match q with
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2.1
  | 3 => f.2.2.2

/-- Which of the four standard wire endings remains after prepending
this packet to a register. -/
def endOf (g : Op) (r : Fin 4) : Fin 4 :=
  match g with
  | .turn => 2
  | .wait => 1
  | .pad => if r=0 ∨ r=3 then 1 else 2
  | _ => 0

theorem joined (r : Fin 4) (g : Op) :
    let v := join 1 24 (joint r) (code g)
    agree (width g) (evolve v 12) v = true ∧
    agree 24 (v >>> width g) (joint (endOf g r)) = true := by
  cases g <;> decide +revert +kernel

def token (g : Op) : Token where
  len := width g
  data := code g
  phase := endOf g
  safe := fun r => joined r g

def reg (q : Q) : Word := ⟨22,state q⟩
def tritReg (z : Weighted.Q) : Word := ⟨16,trit.state z⟩

def size (g : Op) := if g=.merge then 16 else 22

def source (g : Op) (q : Q) := if g=.merge then trit.state (lower q) else state q

private def gate (r : Fin 4) (g : Op) (q : Q) :=
  check (joint r) (state (act g q)) (24+(width g+size g))
    (join 1 24 (joint r) (join 1 (width g) (code g) (source g q)))
    (schedule g q) (units g q)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem tested (g : Op) : ∀ r q, gate r g q = true := by
  cases g <;> decide +kernel

def Register (x : Row) (j : Int) (q : Q) := Has x j 22 (state q)

variable {x : Row} {j : Int} {q : Q} {g : Op}

theorem Register.short (h : Register x j q) :
    Has x j 16 (trit.state (lower q)) := by
  apply Has.replace h (by decide)
  have all : ∀ z : Q, agree 16 (state z) (trit.state (lower z)) = true := by decide +kernel
  exact all q

theorem Register.source (h : Register x j q) (g : Op) :
    Has x j (size g) (Quad.source g q) := by
  by_cases e : g=.merge
  · simpa [size,Quad.source,e] using h.short
  simpa [size,Quad.source,e] using h

theorem Register.raw (h : Register x j q) :
    (!x (j+12)).toNat + 2*(!x (j+16)).toNat = q.val := by
  rw [show (12:Int)=↑(12:Nat) by decide,show (16:Int)=↑(16:Nat) by decide,
    ←h 12 (by decide),←h 16 (by decide)]
  have all : ∀ z : Q, (!(state z).testBit 12).toNat + 2*(!(state z).testBit 16).toNat = z.val :=
    by decide +kernel
  exact all q

def time (g : Op) (q : Q) := 12 * units g q

theorem respond {u : List Token} (wire : Tape x (j-width g) u)
    (cmd : Has x (j-width g) (width g) (code g))
    (input : Has x j (size g) (source g q)) :
    Ready (run x (time g q)) (j+↑(time g q)-width g) (reg (act g q)) u ∧
    ∀ k ≤ units g q, ∀ i, j-width g-↑(span u)-24 ≤ i → i < j-width g →
      run x (12*k) (i+↑(12*k)) = x i := by
  obtain ⟨r,last⟩ := wire.safe.1
  have both := cmd.append (m:=size g) (b:=source g q) (by rw [Int.sub_add_cancel];exact input)
  have start := last.append (m:=width g+size g) (b:=join 1 (width g) (code g) (source g q))
    (by rw [show j-↑(width g)-24+↑(24:Nat)=j-↑(width g) by omega];exact both)
  rw [show j+↑(time g q)-↑(width g)=j-↑(width g)+↑(time g q) by omega]
  have h := checked wire last start (tested g r q)
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem operation (g : Op) (q : Q) :
    Pass [token g] (reg q) (reg (act g q)) (time g q) := by
  constructor
  intro x j v h
  obtain ⟨⟨cmd,wire⟩,input⟩ := h
  rw [span,span,Nat.add_zero]
  exact (respond wire cmd (Register.source input g)).1

@[simp] theorem lower_widen (z : Weighted.Q) : lower (widen z) = z := by decide +revert +kernel

theorem enter (z : Weighted.Q) :
    Pass [token .merge] (tritReg z) (reg (act .merge (widen z))) 216 := by
  constructor
  intro x j v h
  obtain ⟨⟨cmd,wire⟩,input⟩ := h
  rw [span,span,Nat.add_zero]
  refine (respond (g:=.merge) (q:=widen z) wire cmd ?_).1
  rw [source,if_pos rfl,lower_widen]
  exact input

theorem leave (q : Q) : Pass [] (reg q) (tritReg (lower q)) 0 := by
  constructor
  intro x j v h
  simp only [run,span,Int.natCast_zero,Int.add_zero,Int.sub_zero]
  exact ⟨h.tape,Register.short h.reg⟩

end Rule30.Quad
