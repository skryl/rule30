import Rule30.DoubleRelayBobbinTrackRetryRailTime

/-! Decisions become available at a fixed command calendar.
Unserviced report dates may be skipped without a bound, provided
the reader still processes its appointed raw contacts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program)
local notation "D" => Queue.Diagonal.date p

theorem end_order (n : Nat) : n<endAt p n ∧ endAt p n<endAt p (n+1) := by
  have h := positive p (D (3*n+2)+1)
  have e := (Queue.Diagonal.budget p (3*n+2)).1
  have r : D (3*n+2)<D (3*(n+1)+2) := Queue.Diagonal.rising p (by omega)
  exact ⟨by unfold endAt;omega,increasing p (by omega)⟩

variable {p} {r : Choices}

theorem step_same {C E : Column} (a : Valid p r) {n : Nat} (z : Sparse.State)
    (h : ∀t,t<endAt p n → C t=E t) : turn p r C n z=turn p r E n z := by
  rw [←authentic,←authentic]
  have f (b : Bool) (c : Channel) :
      C (contact p r n z b c)=E (contact p r n z b c) :=
    h _ (bounds p r a n z b c).2
  simp only [gather,f]

theorem causal {C E : Column} (a : Valid p r) {n : Nat}
    (h : ∀t,t<endAt p n → C t=E t) :
    reg p r C (n+1)=reg p r E (n+1) ∧ answer p r C n=answer p r E n := by
  have eq : reg p r C n=reg p r E n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have g : ∀t,t<endAt p n → C t=E t :=
        fun t l => h t (Nat.lt_trans l (end_order p n).2)
      rw [reg,reg,ih g,step_same a _ g]
  rw [reg,reg,answer,answer,eq,step_same a _ h]
  exact ⟨rfl,rfl⟩

def report (p : CTS.Program) (r : Choices) (C : Column) (t : Nat) :=
  ∃n,t=endAt p n ∧ answer p r C n=none

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "I" => CTS.initial p w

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
    (∃t,cut≤t ∧ report Fixed.source default (record Fixed.source U) t) ↔
      Halts (Two.step prog) (Two.stopped prog) z :=
  (scheduled _ cut).trans (universal prog z (valid _) (fun _ => True)
    (fun i => ⟨i,Nat.le_refl _,trivial⟩) cut)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail
