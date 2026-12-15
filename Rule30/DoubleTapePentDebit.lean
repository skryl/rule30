import Rule30.DoubleTapePentRewriteStream
import Rule30.TwoFiveFourthCarry

/-!
A command is physically rewritten at the end of a moving blank
interval. Its new bit itself selects hold or debit for an entire
even-width register. The returned low phase is exactly the borrow.
No map is needed at either end or between digits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
open Two.Feedback
open Five.Fourth.Carry (gates opened written)
open Five.PairLatch (terminal exact_borrow)
open Five.Tandem (subtract)
open Rewrite (Pass Signal signal active)
set_option Elab.async false

abbrev value := Five.PairLatch.value

structure Chunk where
  gap : Nat
  bits : List Bool
  even : bits.length%2=0

def enable (d q : Bool) := !(d ^^ q)

namespace Chunk

def op (u : Chunk) (d : Bool) : Pass := ⟨u.gap,d,gates u.bits⟩
def time (u : Chunk) := 3209+11*u.gap+365*u.bits.length
def delay (u : Chunk) := u.gap+1
def site (u : Chunk) : Int := -3-↑u.gap
def front (u : Chunk) (z : Row) := port (Rewrite.offset z u.gap) 5
def charge (u : Chunk) (b : Bool) := !(terminal u.bits b)
def source (u : Chunk) (z : Row) := opened (u.front z) u.bits.length
def result (u : Chunk) (z : Row) := written (u.front z) u.bits.length

theorem period (u : Chunk) (d : Bool) : (u.op d).period=u.time := by
  unfold op Pass.period time
  simp only [Five.Fourth.Carry.cost]
  omega

theorem response (u : Chunk) (d a : Bool) :
    (u.op d).output a=Rewrite.phase (u.charge (!a)) := by
  have e : Rewrite.packet a=Five.Fourth.Carry.launch false (!a) := by cases a <;> rfl
  unfold op Pass.output
  simp only [e,Five.Fourth.Carry.even u.even,charge]
  cases terminal u.bits (!a) <;> rfl

theorem active_next (u : Chunk) (d q : Bool) :
    active ((u.op d).next q)=u.charge (enable d q) := by
  rw [Pass.next,response,Rewrite.active_phase]
  rfl

theorem success (u : Chunk) (b : Bool) :
    u.charge b=false ↔ b=true ∧ value u.bits=0 := by
  rw [charge,exact_borrow]
  simp [value]

variable {u : Chunk} {d q b : Bool} {x y z : Row}

structure Trace (u : Chunk) (z y : Row) (b : Bool) : Prop where
  bit : z u.site=(!b)
  data : u.source z=u.bits
  debit : u.result z=subtract u.bits b
  lower : Down (run z (u.time-u.delay)) y
  phase : Mode (run z (u.time-u.delay)) (Rewrite.phase (u.charge b))

theorem link (a : (u.op d).Trace z y b) : u.Trace z y (!b) := by
  have p := a.issued
  have e : Rewrite.packet b=Five.Fourth.Carry.launch false (!b) := by cases b <;> rfl
  rw [e] at p
  obtain ⟨r,k⟩ := Five.Fourth.Carry.words (w:=u.bits) p
  have t := a.phase
  have g := a.lower
  rw [period,response] at t
  rw [period] at g
  exact ⟨by rw [Bool.not_not];exact a.pin,r,k,g,t⟩

theorem natural (a : Down x ((u.op d).make y)) (m : Signal x q) :
    u.Trace (run x u.delay) y (enable d q) :=
  link (Pass.natural (p:=u.op d) a m)

theorem altered (a : Down x ((u.op d).make y)) (m : Signal x q) :
    u.Trace ((u.op d).change x) y (!(enable d q)) :=
  link (Pass.switched (p:=u.op d) a m)

theorem Signal_at (a : u.Trace z y b) :
    Signal (run z (u.time-u.delay)) (u.charge b) := by
  have v := Rewrite.signal a.phase
  rwa [Rewrite.active_phase] at v

theorem send (a : Down x ((u.op d).make y)) (m : Signal x q) :
    Down (run x u.time) y ∧ Signal (run x u.time) (u.charge (enable d q)) := by
  have v := natural (u:=u) (d:=d) a m
  have t : u.time=u.delay+(u.time-u.delay) := by unfold time delay;omega
  rw [t,run_add]
  exact ⟨v.lower,Signal_at v⟩

theorem balance (a : u.Trace z y b) :
    value (u.result z)+b.toNat=value u.bits+2^u.bits.length*(!u.charge b).toNat := by
  rw [a.debit,charge,Bool.not_not]
  exact Five.Tandem.balance _ _

theorem command (a : Down x ((u.op d).make y)) (m : Signal x q) (t : Nat) (le : t≤u.gap) :
    run x t (-4-2*u.gap+t)=d ∧ Signal (Rewrite.wait x t) q ∧
      ∀ j : Int, -4-2*u.gap+t<j → j< -2-t → run x t j=false :=
  Rewrite.converge (k:=u.gap) (d:=d)
    (y:=Control.Dense.load (Rewrite.codes false) ((u.op d).tail y)) a m le

theorem vary (a : Down x ((u.op d).make y)) (m : Signal x q) (nz : 0<u.bits.length) :
    let z := run x u.delay
    let w := (u.op d).change x
    (∀ j, w j≠z j ↔ j=u.site) ∧
    u.source w=u.source z ∧ u.result w≠u.result z ∧
    Down (run w (u.time-u.delay)) y ∧ Down (run z (u.time-u.delay)) y := by
  have r := natural (u:=u) (d:=d) a m
  have t := altered (u:=u) (d:=d) a m
  refine ⟨Pass.one _ _ ,t.data.trans r.data.symm,?_,t.lower,r.lower⟩
  rw [r.debit,t.debit]
  cases h : u.bits with
  | nil => rw [h] at nz;contradiction
  | cons f w =>
    have e : (f ^^ !enable d q)≠(f ^^ enable d q) := by
      cases f <;> cases enable d q <;> decide
    simp only [subtract,List.cons.injEq]
    exact fun g => e (List.cons.inj g).1

end Chunk
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit
