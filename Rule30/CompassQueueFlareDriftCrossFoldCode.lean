import Rule30.CompassQueueFlareDriftCrossFoldResult

/-! Install two separate parts of the input. The eastern bank has a delay record per requested read. Its actual activation becomes the phase at the start of the western scan. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def records (u : Word) : Input := u.map (fun a => (a,false))
def padding (k m : Nat) := k*m
def bank (k : Nat) (u : Word) := Echo.install (padding k u.length) (records u)
def extract : Word → Word
  | false::b::w => b::extract w
  | _ => []
def parse (k m : Nat) (w : Word) : Hub.Board × Bool × Input :=
  let z := extract (w.drop (6*width k))
  (Hub.Parity.board (z.drop m),false,bank k (z.take m))
def code (k m : Nat) := Hub.code 0 (parse k m)
def row (k : Nat) (u v : Word) := (code k u.length).row (tape k (u++v))
def active (u : Word) := decide (0<weight u)
def accepts (u : Word) := active u=phase u
def site (k : Nat) (u v : Word) := Hub.origin 0 (bank k u).length (Hub.Parity.board v)
def date (k : Nat) (u v : Word) :=
  26*Hub.arrival 0 (bank k u).length (Hub.Parity.board v) false+73
def start (k : Nat) (u : Word) := Gate.stage (bank k u).length

theorem sizes (u : Word) : (records u).length=u.length := List.length_map _
theorem room (k : Nat) (u : Word) :
    (bank k u).length=padding k u.length+u.length := by
  rw [bank,Echo.install.size,sizes]

theorem uncoded (w : Word) : extract (label w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => change a::extract (label w)=a::w;rw [ih]

theorem opened (k : Nat) (u v : Word) :
    parse k u.length (tape k (u++v))=(Hub.Parity.board v,false,bank k u) := by
  have l : 6*width k=(blocks (2*width k)).length := by rw [count];omega
  unfold parse tape
  rw [l,List.drop_left,uncoded]
  dsimp only
  rw [List.drop_left,List.take_left]

theorem installed (k : Nat) (u v : Word) :
    row k u v=Hub.seed 0 (Hub.Parity.board v) false (bank k u) := by
  rw [row,code,Hub.encoded,opened]

theorem contact (k : Nat) (u : Word) : Gate.survives (bank k u)=active u := by
  rw [Gate.survives,bank,Echo.install.count]
  simp [CyclicScan.high,records,List.map_map,Function.comp_def,active,weight]

theorem entered (k : Nat) (u v : Word) :
    Hub.Entry (run (row k u v) (start k u)) (site k u v)
      ((Hub.Parity.board v).slots (Hub.count 0 (bank k u).length (Hub.Parity.board v)) false)
      (active u) := by
  rw [installed,←contact k]
  exact Hub.handoff _ _ _ _

theorem marked (k : Nat) (u v : Word) (e : accepts u) :
    let y := run (row k u v)
    ((∃ t,Meter.alarm y t) ↔ empty (tape k (u++v))) ∧
    (∀ t,CyclicScan.Canal.first y t ↔ empty (tape k (u++v)) ∧ t=date k u v) ∧
    (¬empty (tape k (u++v)) → Meter.Active y) := by
  have h := Hub.detector 0 (Hub.Parity.board v) false (bank k u)
  have f : (Hub.Parity.board v).fire false (Gate.survives (bank k u)) ↔
      empty (tape k (u++v)) := by
    rw [contact,e,stops,phase,phase,CyclicScan.Duet.fold.append]
    change false=true ∨ (!(CyclicScan.Duet.fold v (CyclicScan.Duet.fold u false) || false))=true ↔ _
    simp
  rw [installed]
  exact ⟨h.1.trans f,fun t => (h.2.1 t).trans (and_congr f Iff.rfl),fun l => h.2.2.2 (mt f.mp l)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
