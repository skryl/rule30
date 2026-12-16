import Rule30.ForwardLoomBraidBell110Contact

/-! Six consecutive lows at a single column. All other start times
have a contradictory sample in one of the two command cones.
The test looks at all 39 ordinary offsets, with no phase input. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Packet (Has evolve)
open Plan.Packed (join pack pack_bit pack_lt)
open Pulse110 (Phase stored)
open Routing.Op (LeftEq readied)

def offset (r : Nat) := 6*r/13
def early (s : Phase) (r : Nat) :=
  decide (r<16 ∨ (r=16 ∧ (s=.high ∨ s=.rise)))
def first (s : Phase) (e : Nat) := join 1 26 send.bits (join 1 8 (stored s.data) e)
def second (s : Phase) (d : Bool) (e : Nat) :=
  join 1 31 receive.bits (join 1 9 (pin (stage s) d) e)

def earlyFits (r t : Nat) := decide (offset r+t≤27 ∧ t≤10+offset r)
def lateFits (r t : Nat) := decide (17≤t ∧ offset r+(t-17)≤41 ∧ t-17≤4+offset r)
def earlyBit (s : Phase) (e r t : Nat) :=
  (evolve (first s e) t).testBit (27-offset r-t)
def lateBit (s : Phase) (d : Bool) (e r t : Nat) :=
  (evolve (second s d e) (t-17)).testBit (41-offset r-(t-17))

set_option maxHeartbeats 30000000
set_option maxRecDepth 15000

theorem earlyTable (s : Phase) : ∀e : Fin 16,∀r : Fin 39,early s r.val=true →
    ¬∀i : Fin 6,earlyFits r.val (r.val+i.val)=true →
      earlyBit s e.val r.val (r.val+i.val)=false := by
  cases s <;> decide +kernel

open Trio (laneRun flat free after append broadcast choices)
open Plan.Packed (ones ones_bit bit)

def allHigh (s : Phase) (d : Bool) (r t : Nat) :=
  let input := join 64 31 (flat 64 receive.bits 31)
    (join 64 9 (flat 64 (pin (stage s) d) 9) (free 64 6))
  let out := laneRun 64 input (t-17)
  ((out >>> (64*(41-offset r-(t-17)))) &&& ones 64) == ones 64

theorem highAt {s : Phase} {d : Bool} {r t : Nat} (e : Fin 64)
    (f : lateFits r t=true) (g : allHigh s d r t=true) :
    lateBit s d e.val r t=true := by
  rw [lateFits,decide_eq_true_eq] at f
  have k := after (append e.isLt (broadcast e.isLt (n:=31) (x:=receive.bits))
    (append e.isLt (broadcast e.isLt (n:=9) (x:=pin (stage s) d))
      (choices e.isLt (k:=6)))) (t-17)
  have v := k (41-offset r-(t-17)) (by omega)
  have y := congrArg (fun x => Nat.testBit x e.val) (beq_iff_eq.mp g)
  rw [lateBit,second,←v]
  simpa only [bit,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit,e.isLt,
    decide_true,Bool.and_true] using y

theorem universal (s : Phase) (d : Bool) (h : allowed s d) :
    ∀r : Fin 39,early s r.val=false →
    (r.val=17 ∧ s=.high) ∨
    ¬∀i : Fin 6,lateFits r.val (r.val+i.val)=true →
      allHigh s d r.val (r.val+i.val)=false := by
  cases s <;> cases d <;> first | simp [allowed] at h;done | decide +kernel

theorem lateTable (s : Phase) (d : Bool) (h : allowed s d) :
    ∀e : Fin 64,∀r : Fin 39,early s r.val=false →
    (r.val=17 ∧ s=.high) ∨
    ¬∀i : Fin 6,lateFits r.val (r.val+i.val)=true →
      lateBit s d e.val r.val (r.val+i.val)=false := by
  intro e r w
  rcases universal s d h r w with z|z
  · exact Or.inl z
  right
  intro a
  apply z
  intro i g
  cases c : allHigh s d r.val (r.val+i.val)
  · rfl
  exact False.elim (Bool.false_ne_true ((a i g).symm.trans (highAt e g c)))

theorem markTable : ∀e : Fin 64,∀i : Fin 6,
    lateFits 17 (17+i.val)=true ∧ lateBit .high true e.val 17 (17+i.val)=false := by
  decide +kernel

theorem earlyRun {x y : Row} {s : Phase} (l : LeftEq x (send.load y)) (h : Ready x s) :
    ∃e : Fin 16,∀r t,earlyFits r t=true →
      run x t (1-↑(offset r))=earlyBit s e.val r t := by
  let tail (i : Nat) := x (0+↑(8:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(8:Nat)) 4 (pack tail 4) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-26) 26 send.bits := (readied safeSend l).1
  refine ⟨⟨pack tail 4,pack_lt _ _⟩,?_⟩
  intro r t f
  rw [earlyFits,decide_eq_true_eq] at f
  have k := (cmd.append more).after t (m:=38-2*t) (by omega)
  have g := k (27-offset r-t) (by omega)
  rw [show (-26:Int)+↑t+↑(27-offset r-t)=1-↑(offset r) by omega] at g
  exact g.symm

theorem lateCore {x y : Row} {s : Phase} (l : LeftEq x (receive.load y))
    (h : Ready x (stage s)) :
    ∃e : Fin 64,∀r t,lateFits r t=true →
      run x (t-17) (10-↑(offset r))=lateBit s (x 8) e.val r t := by
  let tail (i : Nat) := x (0+↑(9:Nat)+i)
  have more := Packet.Has.append (ninth h) (show Has x (0+↑(9:Nat)) 6
      (pack tail 6) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-31) 31 receive.bits := (readied safeReceive l).1
  refine ⟨⟨pack tail 6,pack_lt _ _⟩,?_⟩
  intro r t f
  rw [lateFits,decide_eq_true_eq] at f
  have k := (cmd.append more).after (t-17) (m:=46-2*(t-17)) (by omega)
  have g := k (41-offset r-(t-17)) (by omega)
  rw [show (-31:Int)+↑(t-17)+↑(41-offset r-(t-17))=10-↑(offset r) by omega] at g
  exact g.symm

theorem lateRun {x y : Row} {s : Phase} (l : LeftEq (mid x) (receive.load y))
    (h : Ready (mid x) (stage s)) :
    ∃e : Fin 64,∀r t,lateFits r t=true →
      run x t (1-↑(offset r))=lateBit s (mid x 8) e.val r t := by
  obtain ⟨e,z⟩ := lateCore (s:=s) l h
  refine ⟨e,?_⟩
  intro r t f
  have g := z r t f
  rw [lateFits,decide_eq_true_eq] at f
  rw [←g,mid,view_run,view,←run_add,show 17+(t-17)=t by omega,
    show (-9:Int)+(10-↑(offset r))=1-↑(offset r) by omega]

end Rule30.ForwardLoom.Braid.Bell110
