import Rule30.QueueVetoRaceResult
import Rule30.PentaVeilSlot

/-! A growing source with arbitrary finite binary program data. Its
initial pair is produced exactly as in Race. Program data enters the
queue on the first successful generation after the two tested heads. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def code : Word → Word
  | [] => [false]
  | b::w => true::b::code w

def balanced : Word → Word
  | [] => []
  | b::w => b::(!b)::balanced w

def app (w : Word) := List.replicate 896 true ++ balanced (code w)

def program (a b : Bool) (w : Word) : CTS.Program where
  size := 7
  positive := by decide
  rules j := match j.val with
    | 0 => [a,b]
    | 1 | 2 => [true]
    | 3 => app w
    | _ => [true,true]

def initial (a b : Bool) (w : Word) := CTS.initial (program a b w) [true]
def tape (a b : Bool) (w : Word) := line (program a b w) [true]
def second (a b : Bool) (w : Word) (p q : Bool) : CTS.Config (program a b w) :=
  ⟨⟨2,by change 2<7;decide⟩,q::(if p then [true] else [])⟩

def charge : Word → Int
  | [] => 0
  | b::w => charge w + (if b then 1 else -1)

def bias : Nat → Int
  | 0 => -24
  | 1 => -2
  | 2 => -1
  | 3 => 0
  | 4 => -6
  | 5 => -12
  | _ => -18

def score {p : CTS.Program} (s : CTS.Config p) := 7*charge s.tape+bias s.phase.val

variable (a b : Bool) (w : Word) (p q : Bool)

theorem codeLength : (code w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [code,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem balance : charge (balanced w)=0 ∧ (balanced w).length=2*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [balanced,charge,charge,ih.1,List.length_cons,List.length_cons,List.length_cons,ih.2]
    cases b <;> simp <;> omega

theorem addCharge (u : Word) : charge (w++u)=charge w+charge u := by
  induction w with
  | nil => simp [charge]
  | cons b w ih => rw [List.cons_append,charge,charge,ih];omega

theorem ones (n : Nat) : charge (List.replicate n true)=↑n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,charge,ih]

theorem appCharge : charge (app w)=896 := by
  rw [app,addCharge,ones,(balance _).1]
  rfl

theorem appLength : (app w).length=898+4*w.length := by
  rw [app,List.length_append,List.length_replicate,(balance _).2,codeLength]
  omega

theorem bounded : charge w≤(w.length:Int) := by
  induction w with
  | nil => exact Int.le_refl _
  | cons b w ih => rw [charge,List.length_cons];split <;> omega

theorem upper {u : CTS.Program} (s : CTS.Config u) : score s≤7*(s.tape.length:Int) := by
  have h := bounded s.tape
  unfold score bias
  split <;> omega

theorem generation :
    tape a b w 1=[a,b] ∧ tape a b w 2=(second a b w a b).tape ∧
    iterateSource CTS.next (initial a b w) 2=second a b w a b :=
  by cases a <;> exact ⟨rfl,rfl,rfl⟩

end Rule30.QueueVeto.Ridge
