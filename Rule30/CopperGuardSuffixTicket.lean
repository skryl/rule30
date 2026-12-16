import Rule30.CopperGuardSuffixAuthenticate
import Rule30.CopperGuardSuffixStrike
/-!
The calendar of genuine Span stops. A ticket is a raw command number
checked by finite forward execution. Its date is the absolute physical
tick of the first empty launch, before any subsequent evolution.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin
open TrackSignal (atRank table)
open TrackSignal.Span (picture)
open Queue.Flare.Focus.Path (live)

variable (P w : Word)

def ticket (j : Nat) : Bool :=
  decide (∀i : Fin j, (atRank P w i.val).tape≠[]) && decide ((atRank P w j).tape=[])

def stamp (j : Nat) := stride P*age j []

theorem stamp_ge (j : Nat) : j≤stamp P j := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (TrackSignal.Span.period P))
  apply Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=j)))
  rw [age]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem valid (j : Nat) : ticket P w j=true ↔
    live (table P) (Weave.input w) j ∧ CTS.halted (atRank P w j) := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i a => h.1 ⟨i,a⟩,h.2⟩,fun h => ⟨fun i => h.1 i i.isLt,h.2⟩⟩

theorem unique {i j : Nat} (e : ticket P w i=true) (f : ticket P w j=true) : i=j := by
  obtain ⟨a,b⟩ := (valid _ _ _).mp e
  obtain ⟨c,d⟩ := (valid _ _ _).mp f
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (c i h b).elim
  · exact h
  exact (a j h d).elim

theorem outcome : (∃j, ticket P w j=true) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  rw [TrackSignal.first]
  exact exists_congr (valid _ _)

theorem origin : (span P).code.row (Weave.input w)=picture P w 0 :=
  TrackSignal.Span.encoded P _

theorem admitted (j : Nat) (y : Row) :
    Walk P ((span P).code.row (Weave.input w)) j y ∧ Action P y none ↔
    ticket P w j=true ∧ y=(clock P).row (age j []) := by
  rw [origin,TrackSignal.Span.path,valid]
  constructor
  · rintro ⟨⟨a,rfl⟩,b⟩
    have h := (TrackSignal.Span.signal P w j).mp b
    refine ⟨⟨a,h⟩,?_⟩
    change (atRank P w j).tape=[] at h
    rw [picture,h]
  rintro ⟨⟨a,b⟩,rfl⟩
  have h := (TrackSignal.Span.signal P w j).mpr b
  change (atRank P w j).tape=[] at b
  rw [picture,b] at h
  exact ⟨⟨a,by rw [picture,b]⟩,h⟩

end Rule30.Copper.GuardSuffix
