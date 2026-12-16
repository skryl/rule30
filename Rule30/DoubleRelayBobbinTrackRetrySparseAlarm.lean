import Rule30.DoubleRelayBobbinTrackRetrySparseOnline

/-! One fixed physical column for the entire trajectory. The
dates and clock references are determined by the fixed program.
The external arithmetic reader sees just two new samples per
command. All sufficiently late outputs are positive after halt. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column)
set_option Elab.async false

def trace (g : Nat) (x : Row) : Column := fun t => run x t ↑g

theorem physical (g : Nat) (x : Row) : column (seat g x)=trace g x := by
  have h (n : Nat) (i : Int) : run (seat g x) n i=run x n (i+↑g) := by
    induction n generalizing i with
    | zero => simp [run,seat]
    | succ n ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show i-1+↑g=i+↑g-1 by omega,show i+1+↑g=i+↑g+1 by omega]
  funext n
  simp only [column,trace,h,Int.zero_add]

variable (p : CTS.Program) (g : Nat) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X
local notation "H" => CTS.initial p w

def date (n : Nat) := tick p g (3*n+2)
def report (C : Column) (t : Nat) := ∃n,t=date p g n ∧ answer p g C n=none

theorem read_raw (n : Nat) : answer p g F n=(tape p w n).head? := by
  rw [←physical]
  exact online p g w n

theorem exact (n : Nat) :
    answer p g F n=none ↔ CTS.halted (iterateSource CTS.next H n) := by
  rw [read_raw,List.head?_eq_none_iff]
  rfl

theorem dates_rise {n k : Nat} (h : n<k) : date p g n<date p g k :=
  Nat.add_lt_add_left (Queue.Diagonal.rising p (by omega)) _

theorem bounds (n : Nat) :
    g+3*n+2<date p g n ∧
      date p g n<g+2*((Queue.panel p).P*2^(3*n+2)) := by
  have := Queue.Diagonal.budget p (3*n+2)
  unfold date tick
  omega

theorem on_time (t : Nat) :
    report p g F t ↔ ∃n,t=date p g n ∧ CTS.halted (iterateSource CTS.next H n) := by
  simp only [report,exact]

theorem lasting {n k : Nat} (h : answer p g F n=none) (l : n≤k) :
    answer p g F k=none := by
  rw [exact] at *
  have r := remaining H h k
  rw [Nat.sub_eq_zero_of_le l] at r
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero r)

theorem cofinal (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤date p g n ∧ service n ∧ answer p g F n=none) ↔ Halts CTS.next CTS.halted H := by
  constructor
  · rintro ⟨n,_,_,r⟩
    exact ⟨n,(exact ..).mp r⟩
  rintro ⟨m,h⟩
  obtain ⟨n,l,v⟩ := live (max m cut)
  have := bounds p g n
  exact ⟨n,by omega,v,lasting p g w ((exact ..).mpr h) (by omega)⟩

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem universal (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤date Fixed.source g n ∧ service n ∧
      answer Fixed.source g (trace g U) n=none) ↔
    Halts (Two.step prog) (Two.stopped prog) z :=
  (cofinal Fixed.source g (Fixed.input prog z) service live cut).trans (Fixed.correct prog z)

theorem stationary (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source g (trace g U) t) ↔
    Halts (Two.step prog) (Two.stopped prog) z := by
  rw [←universal g prog z (fun _ => True) (fun i => ⟨i,Nat.le_refl _,trivial⟩) cut]
  constructor
  · rintro ⟨t,l,n,rfl,b⟩
    exact ⟨n,l,trivial,b⟩
  rintro ⟨n,l,_,b⟩
  exact ⟨_,l,n,rfl,b⟩

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
