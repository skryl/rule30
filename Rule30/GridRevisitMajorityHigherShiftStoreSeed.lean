import Rule30.GridRevisitMajorityHigherShiftStorePhase

/-!
The two-output table acts on arbitrary rows meeting the same
interface as the real oscillator. No condition is imposed on
the eastern wake. After release the first 118 sites agree with
a specified phase of the certified profile.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Transit.Wake
open Carrier (ray Agree)
open Arithmetic (Tape)
open LampStop.Borrow.Script (Job ticks code)
open Word (Line)
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
set_option Elab.async false

variable {x : Row} {t n u : Nat} {k : Function} {b : Bool} {v : Tape}

def start (x : Row) (t : Nat) (k : Function) (b : Bool) (v : Tape) (u : Nat) :=
  Line (run x t) (origin t 0) (false,b) (supply (script k) (stock (t+190) 0 v u))

theorem depart (h : start x t k b v u) :
    Line (run x (t+189)) (site 0-1-↑(t+189:Nat)) (false,low k b) (stock (t+190) 0 v u) := by
  have a := runScript h
  rw [size,valueAt,←run_add,origin,show site 0-1-↑t-↑(189:Nat)=site 0-1-↑(t+189:Nat) by omega] at a
  exact a

theorem deposited (h : start x t k b v u) :
    Stored x (t+190) 0 v u (low k b) := put (depart h)

theorem releaseAt (h : start x t k b v u) (e : 4∣t+190) (q : u%8=6) :
    Loaded (run x (t+190)) (29-↑(t+190:Nat))
      (tick (feed (initial b) (code (script k))) (true,true)) := by
  have a := openPort (regular h)
  rw [LampStop.Borrow.Script.size,size,←run_add,origin,Chart.addresses.1,
    show (30:Int)-1-↑t-↑(189:Nat)=29-↑(t+189:Nat) by omega] at a
  have p := congrFun (depart h).supply 0
  rw [Chart.addresses.1,stock,headPair,correct e _ q,Diagonal.Packets.readAt,show run (run x (t+189)) 0=run x (t+189) by rfl,
    show (30:Int)-1-↑(t+189:Nat)-1-↑(0:Nat)-1=29-↑(t+189:Nat)-2 by omega,
    show (30:Int)-1-↑(t+189:Nat)-1-↑(0:Nat)=29-↑(t+189:Nat)-1 by omega] at p
  have s := a.next p
  rw [show (29:Int)-↑(t+189:Nat)-1=29-↑(t+190:Nat) by omega] at s
  exact s

theorem window (h : start x t k b v u) (e : 4∣t+190) (q : u%8=6) :
    Loaded (run x (t+190+128)) (29-↑(t+190+128:Nat)) (result k b) := by
  have a := evolve (releaseAt h e q) (flowing (deposited h) e)
  rw [held,←run_add,show (29:Int)-↑(t+190:Nat)-↑(128:Nat)=29-↑(t+190+128:Nat) by omega] at a
  exact a

theorem matched (h : start x t k b v u) (e : 4∣t+190) (q : u%8=6) :
    Agree 118 (ray x (t+190+128)) (ray Chart.sample (phase (low k b) (other k b))) := by
  intro j l
  by_cases z : j≤29
  · exact follows (deposited h) e (by unfold phase;omega) _ z
  let i := (j-29).toNat
  have f : i<90 := by unfold i;omega
  have w := window h e q i (Nat.lt_of_lt_of_le f (fit k b).1)
  have a := congrArg (fun r : Nat => r.testBit i) (fit k b).2
  have g : mask.testBit i=true := by
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    simp [f]
  simp only [slice,Nat.testBit_and,g,Bool.and_true,Nat.testBit_shiftRight,Chart.bit] at a
  rw [ray,show j-↑(t+190+128:Nat)=29-↑(t+190+128:Nat)+↑i by unfold i;omega,w,a,
    show ↑(28+i:Nat)+(1:Int)=j by unfold i;omega]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
