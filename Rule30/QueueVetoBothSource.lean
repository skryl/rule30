import Rule30.FlareTidepoolMovie
import Rule30.TideKernelLane
import Rule30.PentaNeedleTaps

/-! A four-input cyclic tag example. Two different producer
commands emit two independent results. Exhaustion is their NOR. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def program : CTS.Program where
  size := 7
  positive := by decide
  rules j := match j.val with
    | 1 | 3 => [false]
    | 6 => [false,true,true]
    | _ => [true]

def word (a b : Bool) : Word := [a,!a,b,!b]
def initial (a b : Bool) := CTS.initial program (word a b)
def tape (a b : Bool) := line program (word a b)
def state (a b : Bool) := iterateSource CTS.next (initial a b)
def answer (a b : Bool) := !(a || b)

variable (a b : Bool)

theorem generated : tape a b 4=[a,b] ∧ tape a b 5=b::(if a then [true] else []) ∧
    Penta.Veil.issue program 0 a ++ Penta.Veil.issue program 1 (!a)=[a] ∧
    Penta.Veil.issue program 2 b ++ Penta.Veil.issue program 3 (!b)=[b] := by
  cases a <;> cases b <;> decide +kernel

theorem reached (i : Fin 6) :
    tape a b i.val≠[] ∧ i.val+(tape a b i.val).length≤7 := by
  exact (by decide +kernel : ∀a b,∀i : Fin 6,
    tape a b i.val≠[] ∧ i.val+(tape a b i.val).length≤7) a b i

theorem cycle (h : answer a b=false) (n : Nat) : state a b (n+22)=state a b (n+15) := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem remains (h : answer a b=false) (n : Nat) : (state a b n).tape≠[] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n<22
    · exact (by decide +kernel : ∀a b,answer a b=false → ∀j : Fin 22,
        (state a b j.val).tape≠[]) a b h ⟨n,z⟩
    rw [show n=n-22+22 by omega,cycle a b h]
    exact ih _ (by omega)

theorem halts : Halts CTS.next CTS.halted (initial a b) ↔ answer a b=true := by
  constructor
  · rintro ⟨n,v⟩
    cases h : answer a b
    · exact False.elim (remains a b h n v)
    rfl
  intro h
  cases a <;> cases b <;> first | exact ⟨6,rfl⟩ | contradiction

def phase (a b : Bool) : Nat := if a then (if b then 29 else 57) else (if b then 98 else 94)
def data (a b : Bool) : Nat := if a then (if b then 60871 else 58255) else (if b then 38997 else 37429)

def rankBit (a b : Bool) : Key
  | 0 | 4 => a
  | 1 => !a
  | 2 | 5 => b
  | 3 => !b
  | _ => true

def date := 10546
def prefixBits := 6
def literal (a b : Bool) := 5+(data a b <<< prefixBits)
def feed (a b : Bool) : Row := fun i => (literal a b).testBit i.toNat
def row (a b : Bool) := Tidepool.install date (feed a b)

theorem opening : Tidepool.Opens date := by unfold Tidepool.Opens;decide

theorem shared (c d : Bool) (i : Int) (h : i<Tidepool.start date+↑prefixBits) :
    row a b i=row c d i := by
  by_cases l : i<Tidepool.start date
  · exact Tidepool.common _ _ _ _ l
  rw [row,row,Tidepool.install,Tidepool.install,if_neg l,if_neg l,feed,feed]
  have g : (i-Tidepool.start date).toNat<6 := by unfold prefixBits at h;omega
  exact (by decide +kernel : ∀a b c d,∀j : Fin 6,(literal a b).testBit j.val=(literal c d).testBit j.val)
    a b c d ⟨_,g⟩

end Rule30.QueueVeto.Both
