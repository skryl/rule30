import Rule30.CopperGuardForkTime

/-!
A general scheduled read of a raw generated bit. All activation
hypotheses are equalities and liveness facts about the original
moving execution. Nothing here finds an unknown future command.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age)
open Queue.Fast (Clock)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry
open Ruler (frame)

structure Socket where
  prog : Program
  command : Nat
  elapsed : Nat
  budget : Nat

namespace Socket
variable (q : Socket)

def Meets (v : Word) (b : Bool) :=
  live q.prog v (q.command+1) ∧
  ∃ y, (state q.prog v q.command).tape=b::y ∧ age 0 v+q.elapsed=age q.command (b::y)

def width := (Queue.Fast.raw q.prog).length
def halves := (q.width+1)/2
def power := q.halves.log2+1+q.halves
def period := 2^q.power
def base : Row := fun i =>
  if i<0 then Canal.ground 4 (-1-i).toNat else
    ((Queue.Fast.raw q.prog)[i.toNat]?).getD false

theorem north (i : Int) (h : ↑q.width≤i) : q.base i=false := by
  rw [base,if_neg (by omega),List.getElem?_eq_none (by unfold width at h;omega)]
  rfl

theorem south : Canal.Lower q.base (-1) 4 := by
  intro i
  rw [base,if_pos (by omega),show ((-1:Int)-(-1-↑i)).toNat=i by omega]

theorem returns : ∀ i≥0, frame q.base q.period i=q.base i := by
  intro i a
  have h := RayPeriod.blank q.north q.halves _ Nat.lt_log2_self 0 i
    (by unfold halves;omega)
  rw [Ruler.origin,Nat.zero_add] at h
  exact h

theorem dyad (j : Nat) : q.period*2^j%13≠0 := by
  have g (i : Nat) : 2^i%13≠0 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega
  rw [period,←Nat.pow_add]
  exact g _

def clock : Clock where
  x := q.base
  d := 0
  P := q.period
  E := 0
  B j := Copper.locate q.base 0 (-1) (q.period*2^j)
  H := q.returns
  L j := Copper.found q.south (by decide) (q.dyad j)

def bias := GuardBank.adjust q.clock (q.command+1)
def entry (v : Word) := q.bias+age 0 v
def original (v : Word) := q.clock.row (q.entry v)
def ray := q.clock.tap (q.command+1)
def tick := q.period*q.elapsed
def port := Copper.port q.ray q.tick
def seed (v : Word) := Copper.plug (q.original v) q.ray q.tick
def west := q.port-41*↑q.tick

theorem east : q.ray≤0 := by
  change 0-↑(q.clock.distance (q.command+1))≤(0:Int)
  omega

theorem position : q.ray+↑q.tick=q.port+31 := by unfold port Copper.port;omega

theorem above (v : Word) (i : Int) (h : q.ray≤i) : q.seed v i=q.original v i :=
  Copper.upper _ _ _ _ _ h

theorem panel (v : Word) : Coupler.Panel (run (q.seed v) q.tick) q.port :=
  (Copper.fit _ _ _).1

theorem left (v : Word) : Canal.Lower (q.seed v) q.west 4 :=
  Copper.rewound (q.panel v).1

theorem contact {v : Word} {b : Bool} (h : q.Meets v b) :
    run (q.seed v) q.tick (q.port+31)=b := by
  obtain ⟨_,w,_,e⟩ := h
  apply Eq.trans (Copper.fit (q.original v) q.ray q.tick).2
  change frame (q.clock.row (q.entry v)) (q.clock.P*q.elapsed) _=_
  rw [←q.clock.add,entry,Nat.add_assoc,e,GuardMarch.phase,←Nat.add_assoc,ray,
    q.clock.stride,bias,GuardBank.adjusted _ _ _ (Nat.lt_succ_self _)]
  cases b <;> simp [Bool.toNat] <;> omega

end Socket
end Rule30.Copper.GuardFork
