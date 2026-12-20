import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Arbitrary waiting times need only a literal repeat of the 152-ray restore word. The common header and this repeat have no dependence on the three raw operand bits. Both infinite exteriors can be blank.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

variable {x s : Tape} {n i j k : Nat} {a b d c : Bool}

theorem State.build (h : Running x n (8*i) false) (f : drop x n=board b d c s) :
    State x n i b d c := ⟨h,fun j l => (congrFun f j).trans (if_pos l)⟩

def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | m+1 => w++copies w m

theorem cost (w : List Bool) (j : Nat) : width (copies w j)=width w*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [copies,count,ih,Nat.mul_succ,Nat.add_comm]

theorem repeated {u : Trace} {w : List Bool} (g : Works u u w k) (j : Nat) :
    Works u u (copies w j) (k*j) := by
  induction j with
  | zero =>
    intro x s n _ h d _
    exact ⟨⟨h,d⟩,rfl⟩
  | succ j ih =>
    rw [copies,Nat.mul_succ,Nat.add_comm]
    intro x s n
    exact Works.follow g ih

def init (h : Bool) (w : List Bool) (b d c : Bool) (s : Tape) :=
  Machine.Fixed.supply 0 h (prefixTape w (board b d c s))

theorem mounted {w : List Bool} {h : Bool} (f : Works (register h) (register false) w (8*i)) :
    State (init h w b d c s) (16+width w) i b d c := by
  obtain ⟨g,l⟩ := Machine.Fixed.start 0 h (prefixTape w (board b d c s))
  have e := elapsed f (by decide) g l
  rw [Nat.zero_add] at e
  exact State.build e (endStock l)

theorem literals (h : Bool) (w : List Bool) (b d c : Bool) (s : Tape) :
    drop (init h w b d c s) (16+width w)=board b d c s := by
  rw [init,Machine.Fixed.supply,Rec.split,Rec.tail,Machine.Fixed.preload]
  funext j
  exact late _ _ _

theorem install (h : Bool) (w : List Bool) (b d c : Bool) (s : Tape) (j : Nat) :
    let n := 16+width w
    init h w b d c s j =
      if j=9 then h else if j=n+21 then b else if j=n+22 then d else if j=n+23 then c
      else init false w false false false s j := by
  dsimp only
  by_cases l : j<16
  · have e : ∀a : Bool, ∀r : Fin 16, (Field.head a).testBit r.val=
        if r.val=9 then a else (Field.head false).testBit r.val := by decide +kernel
    rw [init,init,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat,
      if_pos l,if_pos l,if_neg (by omega : j≠16+width w+21),if_neg (by omega : j≠16+width w+22),
      if_neg (by omega : j≠16+width w+23)]
    exact e h ⟨j,l⟩
  rw [if_neg (by omega : j≠9)]
  by_cases k : j<16+width w
  · rw [init,init,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat,
      if_neg l,if_neg l,if_neg (by omega : j≠16+width w+21),if_neg (by omega : j≠16+width w+22),
      if_neg (by omega : j≠16+width w+23)]
    exact Field.early w _ _ _ (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 16+width w≤j)
  change drop (init h w b d c s) (16+width w) r=
    if 16+width w+r=16+width w+21 then b else if 16+width w+r=16+width w+22 then d else
    if 16+width w+r=16+width w+23 then c else
      drop (init false w false false false s) (16+width w) r
  have u (q : Nat) : 16+width w+r=16+width w+q ↔ r=q := by omega
  simp only [literals,u,board,Rec.concat]
  by_cases hr : r<24
  · have e : ∀b d c : Bool, ∀r : Fin 24, (code b d c).testBit r.val=
        (if r.val=21 then b else if r.val=22 then d else if r.val=23 then c else
         (code false false false).testBit r.val) := by decide +kernel
    rw [if_pos hr,if_pos hr]
    exact e b d c ⟨r,hr⟩
  simp only [if_neg hr,if_neg (by omega : r≠21),if_neg (by omega : r≠22),
    if_neg (by omega : r≠23)]

theorem common (h : Bool) (w : List Bool) (b d c : Bool) (s : Tape) :
    drop (init h w b d c s) (16+width w+24)=s := by
  rw [Rec.split,literals,board,Rec.tail]

def simple (i : Nat) (b d c : Bool) (s : Tape) := init false (copies restore i) b d c s

theorem direct (i : Nat) (b d c : Bool) (s : Tape) :
    State (simple i b d c s) (16+152*i) i b d c := by
  have f : Works (register false) (register false) (copies restore i) (8*i) :=
    repeated Link.final1 i
  have g := mounted (s:=s) (b:=b) (d:=d) (c:=c) f
  rw [cost,show width restore=152 from rfl] at g
  exact g

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
