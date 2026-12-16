import Rule30.CompassQueueFlareDriftGridWrite

/-! Fixed slots for the swapped pair. A nominal 01 activates neither site, a 10 activates its short slot, and a later slot can still be present. No search for a marked pair at installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)

def oddPins : List Bool → List Bool
  | _::b::w => (!b)::oddPins w
  | _ => []

def interleave : List Bool → List Bool
  | [] => []
  | b::w => b::false::interleave w

def line (w : Word) := List.replicate (5*Scan.width w+3) false ++ interleave (oddPins w)
def compose (c : Encoding) (f : Word → Word) : Encoding where
  left := c.left
  right := c.right
  start w := c.start (f w)
  data w := c.data (f w)

theorem comp (c : Encoding) (f : Word → Word) (w : Word) :
    (compose c f).row w=c.row (f w) := by funext j;rfl

def machine := compose code line

theorem wired (w : Word) : machine.row w=code.row (line w) := comp code line w

theorem combine (a b : Nat) : List.replicate a false ++ List.replicate b false=
    List.replicate (a+b) false := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem normal (n : Nat) :
    interleave (oddPins (pairs n))=List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,oddPins,interleave,ih,show 2*(n+1)=2*n+1+1 by omega,
      List.replicate_succ,List.replicate_succ]
    rfl

theorem placed (i k : Nat) :
    interleave (oddPins (pairs i++([true,false]++pairs k)))=
      List.replicate (2*i) false ++ true::false::List.replicate (2*k) false := by
  induction i with
  | zero =>
    rw [pairs,List.nil_append,List.cons_append,List.cons_append,List.nil_append,oddPins,interleave,normal]
    rfl
  | succ i ih =>
    rw [pairs,List.cons_append,List.cons_append,oddPins,interleave,ih,show 2*(i+1)=2*i+1+1 by omega,
      List.replicate_succ,List.replicate_succ]
    rfl

theorem lands (l : i≤m) : drive (machine.row (data m i)) (span m i) := by
  rw [wired]
  apply sender
  have a : Scan.width (data m i)=m := by
    simp only [Scan.width,data,List.length_append,Scan.pairs_length,List.length_cons,List.length_nil]
    omega
  rw [line,a,data,placed,←List.append_assoc,combine,←span]
  generalize span m i=q
  constructor
  · rw [slot,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self];rfl
  intro k g
  simp [slot,List.getElem?_append_left (by simpa using g : k<(List.replicate q false).length),g]

theorem live (m : Nat) : machine.row (pairs (m+1))=bare := by
  rw [wired]
  apply quiet
  intro k
  rw [line,normal,combine]
  simp [slot,List.getElem?_replicate]
  split <;> rfl

theorem exactDate (l : i≤m) :
    let x := machine.row (data m i)
    First (fun j => CTS.halted (Scan.source (data m i) j)) (span m i) ∧
    First (double (trace x 2)) (date (span m i)) ∧
    ∀j≤span m i,Site (run x (date j)) (span m i-j) (odd j) :=
  ⟨exhaustion l,(lands l).report,fun _ u => (lands l).sites u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
