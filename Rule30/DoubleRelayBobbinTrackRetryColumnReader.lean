import Rule30.DoubleRelayBobbinTrackRetryColumnScan

/-! A chronological reader based entirely on the westbound trials.
The length pass and the execution pass may use different modes at
every address. The program register and its clock are taken from the
initial row. No direct reading of a head tap is required. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

structure Plans where
  boot : Nat → Plan
  work : Nat → Plan

variable (s : Plans) (size d : Nat) (x : Row)
local notation "B" => Queue.board d x

def start (m : Nat) := (points (scan s.boot) B x (m+1)).cutoff

def execute (m : Nat) : Pass :=
  ⟨s.work,Queue.read size d x,3*m,start s d x m⟩

def query (budget n : Nat) :=
  (count B x s.boot budget).map fun m => seen (execute s size d x m) B x n

def stopped (n : Nat) :=
  query s size d x n n == some none

theorem turnaround (m : Nat) :
    (points (scan s.boot) B x (m+1)).cutoff + period B 0*(s.work 0).missed <
      opening (execute s size d x m) B x 0 := (separated (execute s size d x m) B x 0).1

theorem elapsed_work (m n : Nat) :
    (points (execute s size d x m) B x (n+1)).cutoff+period B (3*(n+1))*(s.work (n+1)).missed <
      opening (execute s size d x m) B x (n+1) := (separated _ _ _ _).1

variable (p : CTS.Program) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)
local notation "C" => CTS.initial p w
local notation "A" => execute s p.size D X w.length
local notation "Q" => Queue.board D X

theorem at_command (n : Nat) :
    (points A Q X n).head=⟨elapsed p w n,Queue.limit (3*n) (tape p w n)⟩ := by
  induction n with
  | zero =>
    rw [points,elapsed,Queue.limit,Nat.mul_zero,Nat.zero_add]
    rfl
  | succ n ih =>
    have h : Ruler.frame X (points A Q X n).head.nominal=(Q).deck (3*n) (tape p w n) := by
      rw [ih,(Queue.fixedClock (Queue.ready p w)).1]
      exact arrival p w n
    have z : (A).table=Reader.register p := Reader.header_read p w
    rw [crossed,literal _ _ _ h,ih,z,(Queue.fixedClock (Queue.ready p w)).1,Reader.moved,
      elapsed,Nat.mul_succ 3 n,tape_next]

theorem decoded (n : Nat) :
    seen A Q X n=(tape p w n).head? := by
  apply literal
  rw [at_command,(Queue.fixedClock (Queue.ready p w)).1]
  exact arrival p w n

theorem total (budget n : Nat) :
    query s p.size D X budget n=
      if w.length≤budget then some (tape p w n).head? else none := by
  have e : count Q X s.boot budget=if w.length≤budget then some w.length else none := by
    rw [(Queue.fixedClock (Queue.ready p w)).1,Queue.encoded,Queue.install]
    exact counted ..
  rw [query,e]
  split
  · exact congrArg some (decoded s p w n)
  rfl

theorem exact_answer (n : Nat) :
    stopped s p.size D X n=true ↔ CTS.halted (iterateSource CTS.next C n) := by
  rw [stopped,beq_iff_eq,total]
  split
  · rw [Option.some.injEq,List.head?_eq_none_iff]
    rfl
  rename_i h
  exact iff_of_false (by simp) (fun g => h (consumption C g))

theorem intermittent (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤n ∧ service n ∧ stopped s p.size D X n=true) ↔ Halts CTS.next CTS.halted C := by
  constructor
  · rintro ⟨n,_,_,a⟩
    exact ⟨n,(exact_answer ..).mp a⟩
  rintro ⟨m,h⟩
  obtain ⟨n,l,v⟩ := live (max m cut)
  refine ⟨n,by omega,v,(exact_answer ..).mpr ?_⟩
  have a := remaining C h n
  rw [Nat.sub_eq_zero_of_le (by omega)] at a
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)

theorem universal {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
    (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤n ∧ service n ∧ stopped s 8 (Queue.data Fixed.source).length
      (Fixed.encoding.row (Fixed.input prog z)) n=true) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (intermittent s Fixed.source (Fixed.input prog z) service live cut).trans
    (Fixed.correct prog z)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
