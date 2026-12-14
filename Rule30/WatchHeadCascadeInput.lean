import Rule30.WatchHeadCascadePair

/-!
An actual balance operation supplies the first equality bit. Moving
the first receiver changes its delay but retains the calibrated
equality test. This leaves room for another ordered pair of unary
lengths with its own receiver. Both exteriors remain blank.
-/
namespace Rule30.HeadCascade
open HeadCompare (near)
open HeadBalances (Holds Form)
open PhaseReader (atSite)
open Preload (Before rewind)

structure Input where
  delay : Nat
  gap : Nat
  u : Nat
  d : Nat
  ordered : d≤u
  x : Bool
  k : Bool

namespace Input
variable (c : Input)

def counts : HeadCompare.Case := ⟨c.delay+c.u,c.gap,c.x,false,true⟩
def time := flight false c.delay
def beginTime := 512+c.time
def gateSite := right 1024 c.u-11
def source := c.gateSite-↑c.time
def bottom := left 1024 c.d-17-11-↑c.time
def edge := c.counts.now.right-17
def length := (c.edge-c.bottom).toNat
def width := (c.source-c.bottom).toNat

theorem positions :
    c.counts.prior.left<c.bottom-512 ∧ c.bottom<c.source ∧
    c.source+17<c.edge ∧ c.source+17+2*↑c.time+1024*c.gap=c.edge+2 ∧
    c.counts.prior.right-17=c.edge-512 := by
  obtain ⟨l,t,_⟩ := c.counts.positions
  obtain ⟨a,b⟩ := c.counts.prior_positions
  simp only [edge,bottom,source,gateSite,a,b,l,t]
  simp only [counts,left,right,time,flight,base]
  have g := c.ordered
  simp
  omega

theorem dimensions :
    c.gateSite=1035+2048*c.u ∧ c.time=981+2048*c.delay ∧
    c.counts.a=2*(c.delay+c.u)+1 ∧ c.counts.b=c.counts.a+c.gap := by
  simp [gateSite,right,time,flight,base,counts,HeadCompare.Case.a,HeadCompare.Case.b]
  omega

/-- Low bits in decreasing coordinate order from the end of the
gap. At the moment the NOR pulse is sent this receiver will be ready. -/
def lower (i : Nat) :=
  (block true c.k).testBit (right 1024 c.u-1-i-(left 1024 c.d-17)).toNat

/-- This compiler stage has no equality or gap parameter. -/
def receiver :=
  rewind (block false c.x) c.time
    (rewind (near c.x false true) 11 c.lower)

def aim (j : Int) :=
  if j<c.source then c.receiver (c.source-1-j).toNat
  else (block false c.x).testBit (j-c.source).toNat

def target (i : Nat) := c.aim (c.edge-1-i)

def seed : Row := fun i =>
  if i<c.bottom-512 then decide (i=c.counts.prior.left)
  else if i<c.edge-512 then
    rewind c.counts.prior.bits.word 512 c.target (c.edge-512-1-i).toNat
  else c.counts.prior.bits.word.testBit (i-c.counts.prior.right+17).toNat

theorem initial : Holds c.seed c.counts.prior := by
  have p := c.positions
  constructor
  · constructor
    · rw [seed,if_pos p.1,decide_eq_true rfl]
    intro i hi
    rw [seed,if_pos (by omega)]
    exact decide_eq_false (by omega)
  intro i
  rw [atSite,seed,if_neg (by omega),if_neg (by omega),
    show (c.counts.prior.right+(-17+↑i)-c.counts.prior.right+17).toNat=i by omega]

theorem active : Holds (run c.seed 512) c.counts.now := by
  have u := c.initial.advance
  rwa [c.counts.changed] at u

private theorem loaded : Before c.seed (c.edge-512) c.length
    (rewind c.counts.prior.bits.word 512 c.target) := by
  intro i hi
  unfold length at hi
  rw [seed,if_neg (by omega),if_pos (by omega),
    show (c.edge-512-1-(c.edge-512-1-↑i)).toNat=i by omega]

theorem ready (i : Int) (l : c.bottom≤i) (g : i<c.edge) :
    run c.seed 512 i=c.aim i := by
  have p : Packet.Has c.seed (c.edge-512) (2*512) c.counts.prior.bits.word := by
    intro j _
    rw [←c.positions.2.2.2.2,show c.counts.prior.right-17+↑j=
      c.counts.prior.right+(-17+↑j) by omega]
    exact (Form.port c.initial) j
  have u := wind c.loaded p
  rw [show c.edge-512+↑(512:Nat)=c.edge by omega] at u
  have z := u (c.edge-1-i).toNat (by unfold length;omega)
  rw [target,show c.edge-1-↑(c.edge-1-i).toNat=i by omega] at z
  exact z

end Input
end Rule30.HeadCascade
