import Rule30.LampStopCarrier29RimQuarterEcho

/-! An eleven-ray device with a raw flag followed by a two-bit operand. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

/-- The three bits are at consecutive rays, high flag first. -/
structure State where
  high : Bool
  pair : Fin 4
deriving DecidableEq, Repr

/-- Reverse the pair's sign if requested, then add a fixed amount and
a multiple of the incoming flag modulo four. -/
def State.step (s : State) (rev : Bool) (bias gain : Nat) (toggle : Bool) : State :=
  ⟨s.high ^^ toggle,⟨((if rev then 4-s.pair.val else s.pair.val)+bias+gain*s.high.toNat)%4,
    Nat.mod_lt _ (by decide)⟩⟩

def cycle (s : State) := s.step false 1 2 true

def word (p : Nat) (s : State) :=
  p%256+256*s.high.toNat+512*s.pair.val

def read (x : Row) (n : Nat) : State :=
  ⟨x (-↑(n+8:Nat)),⟨(x (-↑(n+9:Nat))).toNat+2*(x (-↑(n+10:Nat))).toNat,by
    cases x (-↑(n+9:Nat)) <;> cases x (-↑(n+10:Nat)) <;> decide⟩⟩

def tick (q : Carry) (x : Nat) :=
  (x ^^^ (x<<<1 ||| x<<<2 ||| (if q=hot then 3 else if q=warm then 1 else 0)))%2^11
def evolve (u : Nat) (v : Trace) := v.foldl (fun a q => tick q a) u
def Data (x : Row) (n p : Nat) :=
  ∀i : Nat,i<11 → x (-↑(n+i:Nat))=p.testBit i

variable {x : Row} {n p t : Nat} {q : Carry} {v : Trace}


def bits (v : Nat) : State :=
  ⟨v.testBit 8,⟨(v.testBit 9).toNat+2*(v.testBit 10).toNat,by
    cases v.testBit 9 <;> cases v.testBit 10 <;> decide⟩⟩

theorem Data.seen (a : Data x n p) : read x n=bits p := by
  simp only [read,bits,a 8 (by decide),a 9 (by decide),a 10 (by decide)]

theorem bits_word (s : State) (v : Nat) : bits (word v s)=s := by
  have hi : (word v s) / 256=s.high.toNat+2*s.pair.val := by unfold word;omega
  have step (i : Nat) :
      (word v s).testBit (8+i)=(s.high.toNat+2*s.pair.val).testBit i := by
    rw [←hi,show 256=(2:Nat)^8 by decide,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  have f : ∀h : Bool,∀k : Fin 4,
      let a := h.toNat+2*k.val
      a.testBit 0=h ∧ (a.testBit 1).toNat+2*(a.testBit 2).toNat=k.val := by decide +kernel
  have e := f s.high s.pair
  simp only [bits,step 0,step 1,step 2]
  cases s with
  | mk h k =>
    congr 1
    · exact e.1
    exact Fin.ext e.2

def At (x : Row) (n p : Nat) (s : State) := Data x n (word p s)

theorem At.reads {s : State} (h : At x n p s) : read x n=s :=
  (Data.seen h).trans (bits_word _ _)

theorem Data.next (a : Data x n p) (h : trit x n 0=q) :
    Data (frame x 1) n (tick q p) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,tick,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,a _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,a 0 (by decide)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        a (i+1) (by omega),a i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp

theorem Data.run (a : Data x n p) (h : Shows x n v) :
    Data (frame x v.length) n (evolve p v) := by
  induction v generalizing x p with
  | nil => rw [List.length_nil,Ruler.origin];exact a
  | cons q v ih =>
    have g : Shows (frame x 1) n v := by
      intro i l
      have z := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [List.length_cons,Nat.add_comm,Ruler.add]
    exact ih (a.next (h 0 (by simp))) g

theorem Data.until (a : Data x n p) (h : Shows x n v) (l : t≤v.length) :
    Data (frame x t) n (evolve p (v.take t)) := by
  have j : Shows x n (v.take t) := by
    intro i u
    rw [List.getElem_take]
    exact h i _
  have d := a.run j
  rw [List.length_take,Nat.min_eq_left l] at d
  exact d


end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
