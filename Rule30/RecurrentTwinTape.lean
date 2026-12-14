import Rule30.RecurrentTwinLive

/-!
Any finite Boolean instruction stream on the same two backgrounds.
Two independent raw inputs at sites 21 and 32 produce the first
incoming bit. Every subsequent bit comes from the physical output.
-/
namespace Rule30.Recurrent.Twin
open Rule30.Packet Routing Routing.Op
open Couple (Pair both quiet route)

structure Schedule where
  epoch : Nat → Nat
  gap : Nat → Nat
  start : epoch 0 = 0
  add : ∀ i, epoch (i+1) = epoch i + gap i
  good : ∀ i, Good (gap i)

def short : Schedule where
  epoch i := 52*i
  gap _ := 52
  start := rfl
  add i := by omega
  good _ := by unfold Good; decide +kernel

def sparse : Schedule where
  epoch := Couple.sparse.epoch
  gap := Couple.sparse.gap
  start := Couple.sparse.start
  add := Couple.sparse.add
  good i := by
    refine ⟨?_,(Couple.sparse.good i).2⟩
    change 48 ≤ 128+_
    omega

def compile (s : Schedule) : Nat → List Pair → Row
  | _, [] => ground
  | i,c::cs => packet c (Line.clock (s.gap i-48) (compile s (i+1) cs))

def line (s : Schedule) (cs : List Pair) (i : Nat) := compile s i (cs.drop i)
def after (s : Schedule) (cs : List Pair) (i : Nat) :=
  Line.clock (s.gap i-48) (line s cs (i+1))
def digit (cs : List Pair) (i : Nat) := (cs.drop i).headD (true,false)

def state (cs : List Pair) (a b : Bool) : Nat → Bool
  | 0 => !(a && b)
  | i+1 => (digit cs i).2 ^^ !((digit cs i).1 && state cs a b i)

def input (s : Schedule) (cs : List Pair) (a b : Bool) : Row := fun i =>
  if i < 0 then Line.clock 34 (line s cs 0) i else Line.source a b i
def launch (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :=
  frame (input s cs a b) (34+s.epoch i)

theorem compiler_tail (s : Schedule) (i : Nat) (cs : List Pair) :
    Line.Tail (compile s i cs) (s.epoch (i+cs.length)-s.epoch i) := by
  induction cs generalizing i with
  | nil => exact fun _ _ => rfl
  | cons c cs ih =>
    have step := ih (i+1)
    have e : s.epoch (i+1) ≤ s.epoch (i+1+cs.length) := by
      have large (n : Nat) : s.epoch (i+1) ≤ s.epoch (i+1+n) := by
        induction n with
        | zero => exact Nat.le_refl _
        | succ n h =>
          rw [← Nat.add_assoc,s.add (i+1+n)]
          omega
      exact large _
    have := s.add i
    have := (s.good i).1
    have r := tape c _ _ (Line.clock_tail step (s.gap i-48))
    rw [compile,List.length_cons,show i+(cs.length+1)=i+1+cs.length by omega,
      show s.epoch (i+1+cs.length)-s.epoch i =
        (s.epoch (i+1+cs.length)-s.epoch (i+1)+(s.gap i-48))+48 by omega]
    exact r

theorem left_tail (s : Schedule) (cs : List Pair) (a b : Bool) :
    Line.Tail (input s cs a b) (s.epoch cs.length+34) := by
  have t := compiler_tail s 0 cs
  rw [s.start,Nat.zero_add,Nat.sub_zero] at t
  intro i hi
  rw [input,if_pos (by omega),line,List.drop_zero]
  exact Line.clock_tail t 34 i hi

theorem right_tail (s : Schedule) (cs : List Pair) (a b : Bool) (i : Int)
    (hi : 256 ≤ i) : input s cs a b i = false := by
  rw [input,if_neg (by omega)]
  exact seed_right _ _ _ hi

theorem raw (s : Schedule) (cs : List Pair) (a b : Bool) :
    input s cs a b 21 = a ∧ input s cs a b 32 = b := by
  simp only [input,if_neg (by decide : ¬(21:Int)<0),if_neg (by decide : ¬(32:Int)<0)]
  exact Line.sites _ _

theorem apart (s : Schedule) (cs : List Pair) (a b : Bool) (i : Int)
    (u : i ≠ 21) (v : i ≠ 32) : input s cs a b i = input s cs false false i := by
  simp only [input,Line.other a b i u v]

theorem literal (s : Schedule) (cs : List Pair) (a b : Bool) :
    run (input s cs a b) 420 (-120) = state cs a b 0 := by
  have left : LeftEq (input s cs a b) (Line.clock 32 (Line.clock 2 (line s cs 0))) := by
    intro i hi
    rw [input,if_pos hi,← Line.clock_add]
  have p : Has (input s cs a b) 0 256 (Line.initial a b) := by
    intro i hi
    rw [input,if_neg (by omega)]
    exact seed_word _ _ _ hi
  have q := Line.load_segment left p (by decide) (Line.nand_ok a b)
  rw [show phaseBit (a && b) = Line.signal (!(a && b)) by simp [Line.signal]] at q
  have v := q.output.2
  change run (frame (input s cs a b) 32) 4 72 = _ at v
  unfold frame at v
  rw [translate,← run_add] at v
  exact v

theorem entry (s : Schedule) (cs : List Pair) (a b : Bool) :
    Line.At (launch s cs a b 0) (line s cs 0) (tag (state cs a b 0)) := by
  have left : LeftEq (input s cs a b) (Line.clock 32 (Line.clock 2 (line s cs 0))) := by
    intro i hi
    rw [input,if_pos hi,← Line.clock_add]
  have p : Has (input s cs a b) 0 256 (Line.initial a b) := by
    intro i hi
    rw [input,if_neg (by omega)]
    exact seed_word _ _ _ hi
  have q := (Line.load_segment left p (by decide) (Line.nand_ok a b)).skip
  have h : advance (phaseBit (a && b)) 2 = tag (state cs a b 0) := by
    rw [state]; cases a <;> cases b <;> rfl
  rw [launch,s.start,Nat.add_zero,show (34:Nat)=32+2 by rfl,frame_add,← h]
  exact q

theorem peel (s : Schedule) (cs : List Pair) (i : Nat) :
    LeftEq (line s cs i) (packet (digit cs i) (after s cs i)) := by
  unfold line after digit
  rw [line,← List.tail_drop]
  cases cs.drop i with
  | cons c ds => exact fun _ _ => rfl
  | nil =>
    change LeftEq ground (Line.clock 48 (Line.clock (s.gap i-48) ground))
    rw [← Line.clock_add]
    exact Line.fixed_clock _

theorem active {x : Row} {s : Schedule} {cs : List Pair} {i : Nat} {g : Bool}
    (a : Line.At x (line s cs i) (tag g)) :
    Start x (after s cs i) (digit cs i) g := ⟨a.base.trans (peel _ _ _),a.data⟩

theorem running (s : Schedule) (cs : List Pair) (a b : Bool) (i : Nat) :
    Line.At (launch s cs a b i) (line s cs i) (tag (state cs a b i)) := by
  induction i with
  | zero => exact entry _ _ _ _
  | succ i ih =>
    have q := (active ih).view (route i) quiet
    rw [ordinary] at q
    have t := q.next (s.good i) false
    rw [q.read,Bool.xor_false,(active ih).fresh,(active ih).normal,tag_correct,ordinary_advance _ _ (s.good i)] at t
    rw [launch,s.add,← Nat.add_assoc,frame_add,state]
    exact t

theorem exhausted (cs : List Pair) {i : Nat} (le : cs.length ≤ i) : digit cs i = (true,false) := by
  rw [digit,List.drop_eq_nil_of_le le]
  rfl

theorem continuing (cs : List Pair) (a b : Bool) {i : Nat} (le : cs.length ≤ i) :
    state cs a b (i+1) = !(state cs a b i) := by
  rw [state,exhausted cs le]
  simp

end Rule30.Recurrent.Twin
