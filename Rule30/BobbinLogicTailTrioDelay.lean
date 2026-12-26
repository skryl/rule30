import Rule30.BobbinLogicTailTrioDispatch

/-! One fixed field selects a pending command. A common schedule
disjoint from the field continues changing the operand, and the
command eventually runs on that new operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def delay (p : Program) (n : Nat) : Pair :=
  let a := program p 0 (n+1)
  ⟨a.west ++ timer n Hold.start,timer n Hold.stop ++ a.east⟩

def fixedField (f : Bool → Tape) := swapIn (fun b => pack (f b))

def delayed (p : Program) (n : Nat) (f : Bool → Tape) (x : Nat) :=
  Trio.tape ((merge 2 (program demo 0 2) (delay p n)).load (fixedField f)) x

theorem layoutAfter (p : Program) (n : Nat) (v : Tape) :
    (delay p n).load (pack v) = (program p 0 (n+1)).load (later (n+1) v) := by
  simp only [delay,Pair.load,later,List.append_assoc]

theorem deferred (p : Program) (n : Nat) (f : Bool → Tape)
    (b : Bool) (j : Nat) {w : Word} {z : Nat}
    (h : Steps p 0 (18*j+15) w z) (l : w.length=n+1) :
    let s := delayed p n f (initial b j)
    read s (stamp s (200+100*(n+1)))=board (f b) z := by
  have g (u : Tape) := deliver 2 u [b,true] rfl
  have x := ((g (delay p n).west).join (swapIn_ok b (fun i => pack (f i)))).join
    (g (delay p n).east)
  have m := works demo 0 2 (sameSecond b j) rfl x
  dsimp only at m ⊢
  have a (u : Tape) (k : Nat) : scan 0 (Trio.tape u k)=board u k := Energy.install _ _
  rw [Fifo.exact,delayed,a,layout,turns.add]
  have q : turns (board ((program demo 0 2).load
        (later 2 (delay p n).west ++ fixedField f ++ later 2 (delay p n).east)) (initial b j))
      200 = board ((delay p n).load (pack (f b))) (18*j+15) := m
  rw [q,layoutAfter]
  exact works p 0 (n+1) h l (deliver _ _ _ l)

def increment : Instruction :=
  ⟨fun i => if i=0 then ⟨⟨0,0,1⟩,8⟩ else table i,
   by decide +kernel,by decide +kernel⟩

def clockProgram : Program := fun _ => increment

theorem climb (n x t : Nat) :
    Steps clockProgram t (5*x+3) (List.replicate n false) (5*(x+n)+3) := by
  induction n generalizing t x with
  | zero => exact .done
  | succ n ih =>
    rw [List.replicate_succ,show x+(n+1)=x+1+n by omega]
    have g := ih (x+1) (t+1)
    rw [show 5*(x+1)+3=5*x+8 by omega] at g
    exact .step (x:=x) (b:=false) g

def finalCount (b : Bool) (n k : Nat) :=
  if b then 54*k+21+3*(n+1) else 36*k+13+2*(n+1)

/-- The initial branch field is independent of n. The n+1 common calls
increase the operand by five each. Both final operations see digit 3. -/
theorem separated (b : Bool) (n k : Nat) :
    let s := delayed clockProgram n template (initial b (5*k+1))
    read s (stamp s (200+100*(n+1)+100))=board [] (finalCount b n k) := by
  have h := climb (n+1) (18*k+6) 0
  rw [show 5*(18*k+6)+3=18*(5*k+1)+15 by omega] at h
  have a := deferred clockProgram n template b (5*k+1) h List.length_replicate
  have g : Steps (decision b) 0 (5*(18*k+6+(n+1))+3) [false] (finalCount b n k) := by
    cases b
    · rw [show finalCount false n k=2*(18*k+6+(n+1))+1 by
        change 36*k+13+2*(n+1)=_;omega]
      exact .step (x:=18*k+6+(n+1)) (b:=false) .done
    · rw [show finalCount true n k=3*(18*k+6+(n+1))+3 by
        change 54*k+21+3*(n+1)=_;omega]
      exact .step (x:=18*k+6+(n+1)) (b:=false) .done
  dsimp only at a ⊢
  rw [Fifo.exact] at a
  rw [Fifo.exact,turns.add,a]
  exact works (decision b) 0 1 g rfl (Sends.empty _)


/-- Literal input length. The pending command field contributes one
fixed term, and the enclosing schedule grows at most cubically. -/
theorem delayedSize (p : Program) (B : Nat) (h : ∀t,(one (p t)).width ≤ B)
    (n x : Nat) (f : Bool → Tape) :
    (delayed p n f x).length ≤ 35*x + 5*(fixedField f).length +
      5*(program demo 0 2).width + 320*allowance +
      200*(n+1+1)^3*(B+8*allowance) := by
  have a := cubic p B h 0 (n+1) 0 []
  rw [literalSize,←layoutAfter,loadSize,List.length_nil,Nat.mul_assoc 40] at a
  have c := mergeSize (program demo 0 2) (delay p n) 1 2 (by decide)
  rw [Nat.pow_one] at c
  rw [delayed,literalSize,loadSize,Nat.mul_assoc 200]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
