import Rule30.TagRelayApexTriple
import Rule30.TagRelayApexPeriod
import Rule30.TagRelayApexBeaconStream

/-! Exact all-time emptiness, including the first empty step or
permanent silence for each of the eight initial triples. -/
namespace Rule30.TagRelay.Apex.Triple
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Ivy.Fifo (Word line)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def choose (w : Word) : Nibble :=
  entry (((List.finRange 8).find? (fun i => inputs i == w)).getD 0)

theorem choose_inputs (m : Mark) : choose (inputs m)=entry m := by decide +revert +kernel

theorem repeats : Echo.Repeats program 3 := by
  intro n
  unfold program
  rw [Nat.add_comm,same]

theorem encoding : ∃e : Encoding,∀m, Prepared (e.row (inputs m)) m := by
  obtain ⟨e,h⟩ := repeats.encoding (by decide) choose
  refine ⟨e,fun m => ?_⟩
  have g := h (inputs m)
  rwa [choose_inputs] at g

theorem audible : ∀k, Echo.Audible (program k) := fun k => Echo.landing (step k) spins

theorem regular : Beacon.regular false program :=
  fun k => Beacon.finish (step k) (k:=spins) (by decide)

variable {x y : Row} {m r : Mark}

theorem mark (g : Prepared x m) (n : Nat) :
    run x (visit*n+2115) sensor=decide (reaches m n=[]) := by
  rw [←clock]
  change run x (Echo.sample program n) sensor=_
  rw [Echo.mark audible g n,decide_eq_decide]
  exact empty m n

theorem trace (g : Prepared x m) (h : Prepared y r) (t : Nat) :
    run x t sensor≠run y t sensor ↔
      ∃n,t=visit*n+2115 ∧ (reaches m n=[] ↔ reaches r n≠[]) := by
  rw [Echo.trace audible g h t]
  simp only [Echo.sample,clock,ne_eq,←empty,position]

theorem alarm (g : Prepared x m) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*n+2109 ∧ reaches m n=[] := by
  rw [Beacon.stream g regular]
  simp only [clock,←empty,position]

/-- Little-endian labels. The four distinct first-empty times belong to
000, 100, 010 and 111. The four remaining inputs never reach empty. -/
def ended (m : Mark) (n : Nat) : Bool :=
  (m==0 && 3≤n) || (m==1 && 4≤n) || (m==2 && 5≤n) || (m==7 && 11≤n)

theorem cycle (m : Mark) (n : Nat) : position m (11+n+3)=position m (11+n) := by
  induction n with
  | zero => decide +revert +kernel
  | succ n ih =>
    rw [show 11+n.succ+3=11+n+3+1 by omega,show 11+n.succ=11+n+1 by omega,next m (11+n+3),next m (11+n),ih]
    unfold move program
    rw [same]

theorem criterion (m : Mark) (n : Nat) : reaches m n=[] ↔ ended m n=true := by
  rw [←empty]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<14
    · exact (show ∀a : Mark,∀b : Fin 14,position a b.val=5 ↔ ended a b.val=true
          by decide +kernel) m ⟨n,l⟩
    have e : n=11+(n-14)+3 := by omega
    have a := cycle m (n-14)
    rw [←e] at a
    rw [a,ih _ (by omega)]
    unfold ended
    simp [show 3≤11+(n-14) by omega,show 4≤11+(n-14) by omega,show 5≤11+(n-14) by omega,
      show 3≤n by omega,show 4≤n by omega,show 5≤n by omega,show 11≤n by omega]

theorem physical : ∃e : Encoding,∀m,
    (∀n,∃j, Holly.Home.Sixteen.Ready (run (e.row (inputs m)) (visit*n)) (Stream.tape program n) j ∧
      tape n j=line source (inputs m) n) ∧
    (∀dense t,Beacon.found false dense (e.row (inputs m)) t ↔
      ∃n,t=visit*n+2109 ∧ ended m n=true) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun m => ⟨execute (h m),?_⟩⟩
  intro dense t
  rw [alarm (h m)]
  simp only [criterion]

end Rule30.TagRelay.Apex.Triple
