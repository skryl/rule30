import Rule30.BobbinLogicTailPrimeEpochTurn
import Rule30.BobbinLogicTailPrimeEpochResumeGate

/-!
The 24-tick operations on the released Epoch encoding. The local
transition laws allow arbitrary high cells, even ones that vary
between visits. At every finite precision a common controller
transports all distinctions at all times.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Turn
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (alt strip)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

variable {x y s : Tape} {n i j : Nat} {b c : Bool} {u : Fin 8}

theorem history (b : Bool) (s : Tape) (t : Nat) :
    register (board b s) t=
      fillTrace (walk (strip t) (Repeat.manyBits (strip t) (plate b)).testBit 17) s := by
  rw [register,Quad.Pulse.Beat.Toggle.action (input b s).1,(input b s).2,path]

theorem carry (b : Bool) (t : Nat) :
    Same n (register (board b x) t) (register (board b y) t) ↔ Same n x y := by
  rw [history,history,Resume.sameFill]

theorem transport (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧ ∀p t i j b c,
      Same m (register (board p (stored i b empty)) t)
        (register (board p (stored j c empty)) t) ↔
      (2*i+b.toNat)%2^(k+5)=(2*j+c.toNat)%2^(k+5) := by
  obtain ⟨m,l,g,h⟩ := classes k
  exact ⟨m,l,g,fun _ _ _ _ _ _ => (carry _ _).trans (h _ _ _ _)⟩

/-- At fixed c these are two affine bijections on three bits. -/
def move (b c : Bool) (u : Fin 8) : Fin 8 :=
  if b then u+(if c then 5 else 7)
  else if c then 6+3*u else 4-u

def offset (b : Bool) : Nat := if b then 6 else 4
def leadIn (b : Bool) : Trace := digits (if b then "020212" else "0020")
def enable (b c : Bool) (u : Fin 8) :=
  if b then c || u.val.testBit 2 else !c || (u.val.testBit 2 ^^ u.val.testBit 0)

theorem signal (b : Bool) (s : Tape) :
    register (board b s) (offset b)=fillTrace (leadIn b).reverse s := by
  have h : walk (strip (offset b))
      (Repeat.manyBits (strip (offset b)) (plate b)).testBit 17=(leadIn b).reverse := by
    cases b <;> decide +kernel
  rw [history,h]

private theorem check : ∀ (b c : Bool) (u : Fin 8),
    let r := fillTrace (leadIn b).reverse (Resume.code c u)
    r 2=(c==b) ∧ (r 3 || r 2)=enable b c u ∧
      ∀j : Fin 4, act b (Resume.code c u) j.val=Resume.code c (move b c u) j.val := by
  decide +kernel

theorem step (b : Bool) (h : Same 4 s (Resume.code c u)) :
    Same 4 (act b s) (Resume.code c (move b c u)) := by
  intro j l
  exact (fillLocalMany h _ j l).trans ((check b c u).2.2 ⟨j,l⟩)

theorem writes (b : Bool) (h : Same 4 s (Resume.code c u)) :
    register (board b s) (offset b) 2=(c==b) ∧
    register (board b s) (offset b+1) 4=
      (register (board b s) (offset b) 4 ^^ enable b c u) := by
  have l := fillLocalMany h (leadIn b).reverse
  rw [gate,signal,l 2 (by decide),l 3 (by decide)]
  exact ⟨(check b c u).1,by rw [(check b c u).2.1]⟩

def quotient (b c : Bool) (u : Fin 8) : Nat → Fin 8
  | 0 => u
  | j+1 => move (alt b j) c (quotient b c u j)

theorem acts (b : Bool) (h : Same 4 s (Resume.code c u)) (j : Nat) :
    Same 4 (data b s j) (Resume.code c (quotient b c u j)) := by
  induction j with
  | zero => exact h
  | succ j ih => exact step _ ih

theorem action (b : Bool) (h : Same 4 s (Resume.code c u)) (j : Nat) :
    let t := 24*j+offset (alt b j)
    let v := quotient b c u j
    decode (register (board b s) (24*j))=value v c ∧
    register (board b s) t 2=(c==alt b j) ∧
    register (board b s) (t+1) 4=
      (register (board b s) t 4 ^^ enable (alt b j) c v) := by
  have e : ∀ (c : Bool) (v : Fin 8), decode (Resume.code c v)=value v c := by decide +kernel
  have f := acts b h j
  dsimp only
  rw [atBeat,decode_same f,e]
  refine ⟨rfl,?_⟩
  rw [Nat.add_assoc,register,Ruler.add,forever,register,Ruler.add,forever]
  exact writes _ f

/-- The same two instructions in the opposite order add two to the
result, regardless of tag and initial quotient. -/
theorem order (c : Bool) (u : Fin 8) :
    move false c (move true c u)=move true c (move false c u)+2 := by
  decide +revert +kernel

theorem visible (h : Same 4 s (Resume.code c u)) :
    register (board true s) 48 2=(!register (board false s) 48 2) := by
  have e : ∀ (c : Bool) (u : Fin 8),
      Resume.code c (quotient true c u 2) 2=(!Resume.code c (quotient false c u 2) 2) := by decide +kernel
  rw [show 48=24*2 by rfl,atBeat,atBeat,acts true h 2 2 (by decide),acts false h 2 2 (by decide)]
  exact e _ _

end Field.Pair.Prime.Epoch.Half.Memory.Turn
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
