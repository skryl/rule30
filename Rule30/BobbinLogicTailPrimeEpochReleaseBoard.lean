import Rule30.BobbinLogicTailPrimeEpochReleaseOrbit

/-!
A single physical board from a list of weighted formulas, a Boolean
formula and a freely loaded suffix. The setup fee contributes a
multiple of four complete clocks, independent of the assignment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {α : Type}

def pad (v : Tally.Program α) := (9*(29+Tally.fee (Tally.code v)))%16
def wall (v : Tally.Program α) := Setup.wall v (pad v)
def boundary (u : Tally.Program α) (r : Formula α) := wall (Initial.program u r)+559
def offset (v : Tally.Program α) := Setup.base v (pad v)/4
def index (a : α → Bool) (u : Tally.Program α) (r : Formula α) :=
  offset (Initial.program u r)+Tally.total a u
def tick (i : Nat) := 48*i+431

theorem align (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let v := Initial.program u r
    Setup.base v (pad v)+Tally.total a v=4*index a u r+(r.eval a).toNat ∧
    pos (index a u r)=pos (Tally.total a u) := by
  have h : Setup.base (Initial.program u r) (pad (Initial.program u r))%16=0 := by
    unfold Setup.base pad;omega
  dsimp only [index,offset]
  rw [Initial.score]
  refine ⟨by omega,?_⟩
  apply Fin.ext
  simp only [pos];omega

theorem budget (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let v := Initial.program u r
    boundary u r+8≤2823+12940*Tally.work v ∧
    tick (index a u r)+1≤2040+9156*Tally.work v := by
  have h := Tally.estimates (Initial.program u r)
  have l := Tally.bounded a (Initial.program u r)
  have e := (align a u r).1
  dsimp only [boundary,wall,Setup.wall,tick]
  unfold Setup.base pad at *
  omega

def feeder (s : Tape) := Rec.concat Release.panel.testBit 559 (Repeat.unscan Switch.two s)
def seed (a : α → Bool) (v : Tally.Program α) (s : Tape) :=
  Setup.seed a v (pad v) (feeder s)
def initial (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape) :=
  steps (seed a (Initial.program u r) s) 2
def board (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape) :=
  RingScan.row (initial a u r s)
def data (x : Row) (n t : Nat) : Tape := fun j => Rule30.run x t (↑t-↑(n+j:Nat))

theorem launch (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape) :
    let x := seed a (Initial.program u r) s
    watch x (boundary u r) (index a u r) (r.eval a) ∧
    drop x (boundary u r)=Repeat.unscan Switch.two s := by
  obtain ⟨h,p,l⟩ := Setup.launch a (Initial.program u r) (pad (Initial.program u r)) (feeder s)
  rw [(align a u r).1] at h p
  have w := Stage.unpack l
  have ok : Release.Works (r.eval a) := by cases r.eval a;exact Release.low;exact Release.high
  exact ⟨Release.transmit (by unfold wall Setup.wall;omega) h p w.1 ok,w.2⟩

theorem west (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape) (j : Nat) :
    board a u r s (-↑(boundary u r+j:Nat))=s j := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(boundary u r+j:Nat):Int).toNat=boundary u r+j by omega]
  obtain ⟨h,d⟩ := launch a u r s
  exact congrFun (shifted h d) j

theorem east (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape)
    (z : Int) (h : 0<z) : board a u r s z=false := RingScan.blank _ _ h

theorem output (a : α → Bool) (u : Tally.Program α) (r : Formula α) (s : Tape) :
    let i := index a u r
    data (board a u r s) (boundary u r) (tick i)=result i (r.eval a) s := by
  obtain ⟨h,d⟩ := launch a u r s
  have p := receive h d
  rw [show Release.date (index a u r)+8=2+tick (index a u r) by unfold Release.date tick;omega,
    steps_add] at p
  intro i
  funext j
  rw [data,board,SixPulse.sample]
  exact congrFun p j

theorem useAddress (x : Tape) (n t : Nat) :
    let z := data (RingScan.row x) n t
    data (RingScan.row x) n (t+1) 7=(z 7 ^^ (z 6 || z 5)) := by
  dsimp only [data]
  rw [SixPulse.sample,SixPulse.sample,SixPulse.sample,SixPulse.sample]
  rfl

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
