import Rule30.DoubleRelayBobbinTrackRetryRailDoubleRead

/-! After the original input is exhausted, each decision is directly
read from the raw pair even at the first generated command. Service
at any cofinal subsequence witnesses the same halting predicate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable {p : CTS.Program} {r : Plan}

def report (p : CTS.Program) (r : Plan) (C : Column) (t : Nat) :=
  ∃n,t=endAt p n ∧ answer p r C n=none

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "I" => CTS.initial p w

theorem generated_pair (a : Valid p r) {n : Nat} (l : w.length≤n) :
    let u := measure p r F n (reg p r F n)
    decode u.1 u.2=(tape p w n).head? := by
  have k := (ready w a n).1
  rw [←online w a n,answer]
  cases e : reg p r F n with
  | after c => rfl
  | before f =>
    rw [e] at k
    have b := tentative w a k
    rw [List.drop_eq_nil_of_le l,List.head?_nil] at b
    rw [step,b]
    rfl

theorem generated_high (a : Valid p r) {n : Nat} (l : w.length≤n) :
    F (time p r n (reg p r F n) .head)=false ↔ (tape p w n).head?=some true := by
  rw [←generated_pair w a l]
  have h : ∀x y, x=false ↔ decode x y=some true := by decide
  exact h _ _

theorem exact (a : Valid p r) (n : Nat) :
    answer p r F n=none ↔ CTS.halted (iterateSource CTS.next I n) := by
  rw [online w a,List.head?_eq_none_iff]
  rfl

theorem emitted (a : Valid p r) (t : Nat) :
    report p r F t ↔ ∃n,t=endAt p n ∧ CTS.halted (iterateSource CTS.next I n) := by
  simp only [report,exact w a]

theorem cofinal (a : Valid p r) (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤endAt p n ∧ service n ∧ answer p r F n=none) ↔ Halts CTS.next CTS.halted I := by
  constructor
  · rintro ⟨n,_,_,u⟩
    exact ⟨n,(exact w a n).mp u⟩
  rintro ⟨m,h⟩
  obtain ⟨n,l,v⟩ := live (max m cut)
  have := (end_order p n).1
  refine ⟨n,by omega,v,(exact w a n).mpr ?_⟩
  have z := remaining I h n
  rw [Nat.sub_eq_zero_of_le (by omega)] at z
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem universal (a : Valid Fixed.source r)
    (service : Nat → Prop) (live : ∀i,∃n,i≤n ∧ service n) (cut : Nat) :
    (∃n,cut≤endAt Fixed.source n ∧ service n ∧
      answer Fixed.source r (record Fixed.source U) n=none) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (cofinal (Fixed.input prog z) a service live cut).trans (Fixed.correct prog z)

theorem scheduled (C : Column) (cut : Nat) :
    (∃t,cut≤t ∧ report p r C t) ↔
      ∃n,cut≤endAt p n ∧ True ∧ answer p r C n=none := by
  constructor
  · rintro ⟨t,l,n,rfl,b⟩
    exact ⟨n,l,trivial,b⟩
  rintro ⟨n,l,_,b⟩
  exact ⟨_,l,n,rfl,b⟩

theorem fixed (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source simple (record Fixed.source U) t) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (scheduled _ cut).trans (universal prog z (available _) (fun _ => True)
    (fun i => ⟨i,Nat.le_refl _,trivial⟩) cut)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
