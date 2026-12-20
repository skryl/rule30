import Rule30.BobbinLogicReturnCyclerScan
import Rule30.BobbinLogicTailResonanceQuotientCycle
import Rule30.BobbinLogicEnergyResult

/-! The instruction stream writes the operand of a following base-five
test. Only the five appendants are used. The setup word depends on the
desired continuation and mode but is independent of the stream. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
open Action (rep)
open Drift (Sends)
open Calls.Tail.Resonance.Quotient (entry site duration)
set_option Elab.async false

def clock (m : Mode) : Tape := 0::0::route m

def setup (m : Mode) (t : Tape) := Drift.convert (clock m) (packet m 0) t

def initial (m : Mode) (t : Tape) (xs : Script) :=
  Energy.literal 0 (setup m t ++ scanWord xs)

theorem initial_size (m : Mode) (t : Tape) (xs : Script) :
    (initial m t xs).length = 5*(setup m t).length+25*cost xs := by
  rw [initial,Energy.size,List.length_append,scan_size]
  change 5*((setup m t).length+5*cost xs)+0=_
  omega

theorem launch (m : Mode) (t : Tape) (xs : Script) :
    turns (Fifo.scan 0 (initial m t xs)) (steps m) =
      ⟨0,t++rep (result m) (total 0 xs)⟩ := by
  have a : Sends (clock m) (setup m t) (packet m 0) t :=
    Drift.realizes _ _ _ (by simp [clock,packet])
  have b := a.join (scan m 0 xs)
  have h := Scale.closes (a:=setup m t ++ scanWord xs) (p:=0) (q:=0)
    (i:=clock m) (by rw [b.1];rfl)
  rw [b.2,show (clock m).length=steps m by cases m <;> rfl] at h
  rw [initial,Energy.install,h]

theorem binary (m : Mode) (t : Tape) (xs : Script) :
    let w := initial m t xs
    Fifo.read w (stamp w (steps m))=⟨0,t++rep (result m) (total 0 xs)⟩ ∧
      HiddenTile.Ivy.Fifo.line Bobbin.source w (stamp w (steps m+1)) =
        children (t++rep (result m) (total 0 xs)) := by
  dsimp only
  constructor
  · rw [Fifo.exact,launch]
  · rw [stamp,produced,Fifo.exact,launch]

theorem active (t : Tape) (xs : Script) :
    turn (turns (Fifo.scan 0 (initial .charged t xs)) 54) =
      turn (entry 0 t (total 0 xs)) := by
  rw [show 54=steps .charged from rfl,launch]
  have e := Rebase.inside 0 (total 0 xs) 0 t []
  rw [List.append_nil,List.append_nil,show Rebase.scalar 0=1 from rfl,Nat.one_mul] at e
  exact e

theorem proceeds (t : Tape) (xs : Script) (n : Nat) :
    turns (Fifo.scan 0 (initial .charged t xs)) (54+(n+1)) =
      turns (entry 0 t (total 0 xs)) (n+1) := by
  rw [turns.add,Nat.add_comm n 1,turns.add,turns.add (entry _ _ _)]
  have a (s : State) : turns s 1=turn s := rfl
  rw [a,a,active]

theorem select (xs : Script) (g : Bool → Tape) (n : Nat) (b : Bool)
    (h : total 0 xs=Calls.Tail.Resonance.Quotient.count n b) :
    let w := initial .charged (site 0 g) xs
    Fifo.read w (stamp w (54+duration b)) =
      ⟨Calls.Tail.Resonance.Quotient.terminal b,g b++Calls.Tail.Resonance.Memory.data n⟩ := by
  dsimp only
  have e := proceeds (site 0 g) xs (duration b-1)
  rw [show duration b-1+1=duration b by cases b <;> rfl,h,
    Calls.Tail.Resonance.Quotient.start] at e
  rw [Fifo.exact,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
