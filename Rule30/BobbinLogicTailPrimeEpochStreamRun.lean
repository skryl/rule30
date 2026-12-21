import Rule30.BobbinLogicTailPrimeEpochStreamSeries
import Rule30.BobbinLogicTailPrimeEpochLayers

/-!
Pass from the batch calculation to a single physical instruction stream.
The chosen lane and rotation select the initial controller. The test bits
are discarded. Arbitrary data, with no restriction on its western
continuation, may be installed in their place.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {d n i j k c z : Nat} {s t : Tape}

theorem turnSmall (hc : c<65536) (k : Nat) : turns c k<65536 := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [turns,turn];omega

theorem turnBit (hc : c<65536) (hj : j<16) :
    (turn c).testBit j=c.testBit ((j+1)%16) := by
  rw [turn,Nat.add_comm,show 32768=2^15 by decide,
    Nat.testBit_two_pow_mul_add _ (show c/2<2^15 by omega)]
  by_cases l : j<15
  · rw [if_pos l,Nat.mod_eq_of_lt (by omega),Nat.testBit_add_one]
  have e : j=15 := by omega
  rw [e,if_neg (by decide),show 15-15=0 by decide,show (15+1)%16=0 by decide]
  simp [Nat.testBit_zero]

theorem turnsBit (hc : c<65536) (k j : Nat) :
    (turns c k).testBit (j%16)=c.testBit ((k+j)%16) := by
  induction k generalizing j with
  | zero => rw [turns,Nat.zero_add]
  | succ k ih =>
    rw [turns,turnBit (turnSmall hc k) (Nat.mod_lt _ (by decide)),ih,
      show (k+(j%16+1))%16=(k+1+j)%16 by omega]

/-- The changed bit at a common prefix boundary is independent of
the initial bit there. -/
theorem delta (a : Trace) (h : Same d s t) :
    (s d ^^ fillTrace a s d)=(t d ^^ fillTrace a t d) := by
  have e : s d=t d ↔ fillTrace a s d=fillTrace a t d := by
    constructor
    · intro q
      have z : Same (d+1) s t := by
        intro j l
        by_cases x : j=d
        · rwa [x]
        exact h _ (by omega)
      exact fillLocalMany z a d (by omega)
    intro q
    have z : Same (d+1) (fillTrace a s) (fillTrace a t) := by
      intro j l
      by_cases x : j=d
      · rwa [x]
      exact fillLocalMany h a _ (by omega)
    exact (Resume.sameFill a).mp z d (by omega)
  generalize s d=x,t d=y,fillTrace a s d=u,fillTrace a t d=v at *
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

structure Choice (d n z c : Nat) where
  slot : Nat
  inside : slot<n
  start : Nat
  early : start<16
  spec : turns (script d n z slot) start=c

def Choice.stock (p : Choice d n z c) (s : Tape) :=
  Rec.concat (path d n z p.slot p.start) d s

def Choice.row (p : Choice d n z c) (s : Tape) :=
  Quad.Pulse.Beat.Toggle.board (p.stock s)

def Choice.snap (p : Choice d n z c) (s : Tape) (j : Nat) :=
  Layers.view (p.stock s) (24*j)

theorem Choice.initial (p : Choice d n z c) (s : Tape) :
    drop (p.stock s) d=s := Rec.tail _ _ _

theorem Choice.west (p : Choice d n z c) (s : Tape) (j : Nat) :
    p.row s (-↑(d+j:Nat))=s j := by
  change Three.western (p.row s) (d+j)=s j
  rw [Choice.row,(Quad.Pulse.Beat.Toggle.installed _).2]
  exact congrFun (p.initial s) j

theorem Choice.raw (p : Choice d n z c) (s : Tape) (j r : Nat) :
    p.snap s j (d+r)=Rule30.run (p.row s) (24*j) (↑(24*j:Nat)-↑(d+r:Nat)) :=
  cell d (p.row s) (24*j) r

theorem Choice.next (p : Choice d n z c) (s : Tape) (j : Nat) :
    p.snap s (j+1)=fillTrace (stack 2) (p.snap s j) := by
  rw [Choice.snap,Choice.snap,Nat.mul_succ,show 24=12*2 by decide,
    Layers.advance,Quad.Pulse.Beat.Toggle.multiple]

theorem Choice.present (p : Choice d n z c) (h : Ready d n z) (s : Tape) (j : Nat) :
    Same d (p.snap s j) (path d n z p.slot ((p.start+j)%16)) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,Nat.mod_eq_of_lt p.early,Choice.snap,Nat.mul_zero,Layers.start]
    exact fun _ l => if_pos l
  | succ j ih =>
    rw [p.next]
    have b := motion p.inside d z ((p.start+j)%16)
    have g : Same d (fillTrace (stack 2) (p.snap s j))
        (path d n z p.slot ((p.start+j)%16+1)) :=
      Same.trans (fillLocalMany ih _) b.cut.cut.symm
    by_cases a : (p.start+j)%16=15
    · rw [a] at g
      rw [show (p.start+(j+1))%16=0 by omega]
      exact g.trans (restored p.inside h)
    rw [show (p.start+(j+1))%16=(p.start+j)%16+1 by omega]
    exact g

theorem Choice.rest (p : Choice d n z c) (h : Ready d n z) (s : Tape) :
    Layers.Rest (p.stock s) d 32 := by
  have e := p.present h s 16
  rw [show (p.start+16)%16=p.start by have := p.early;omega] at e
  exact e.trans (show Same d (p.stock s) (path d n z p.slot p.start) from
    fun _ l => if_pos l).symm

theorem Choice.execute (p : Choice d n z c) (h : Ready d n z) (hd : 14≤d) (s : Tape) (j : Nat) :
    p.snap s (j+1) d=(p.snap s j d ^^ c.testBit (j%16)) := by
  have z0 : script d n z p.slot<65536 := Nat.mod_lt _ (by decide)
  have q := delta (stack 2) (p.present h s j)
  have b := motion p.inside d z ((p.start+j)%16)
  have e : c.testBit (j%16)=_ := (congrArg (fun w : Nat => w.testBit (j%16)) p.spec.symm).trans
    (turnsBit z0 p.start j)
  rw [e,scriptBit p.inside hd (Nat.mod_lt _ (by decide)),b d (by omega),←q,p.next]
  simp

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
