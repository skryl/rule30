import Rule30.TrackFlagGlidePhoto

/-! Silent travel can drop a high after a decision has been made.
Every reset and every first positive observation survives. Therefore
the monitor is in the original state at every strobe and emits exactly
the original alarms, including on nonhalting inputs. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {w z : Word} {a : Int} {u i : Nat} {r : Bool}

theorem firstSince (l : live p z i)
    (h : armed (signal p ((Queue.code p).row w)) (day p z i r)=true) :
    ∀j,j<i → value p ((Queue.code p).row w) z j r=false := by
  obtain ⟨s,d,b,y,c⟩ := (lastHigh _ _).mp h
  have k : s≤beginAt p z := by
    rcases (high p w s).mp y with ⟨v,hv⟩|⟨v,j,a,_,hv,_⟩
    · have bound : day p z i r≤day p z i true := by cases r <;> have := times l.2 i <;> omega
      rw [hv] at d ⊢
      exact Nat.le_of_not_lt (fun q => noMarker l q (Nat.lt_of_lt_of_le d bound))
    rw [hv] at b
    have m : day p v j a%3=if a then 2 else 1 := signs ..
    cases a <;> simp at m <;> omega
  intro j g
  have y : live p z j := ⟨Nat.lt_trans g l.1,l.2⟩
  exact (sample w y r).symm.trans (c _ (Nat.lt_of_le_of_lt k (later l.2 j r)) (beforeDay l g r r))

theorem keep (b : Anchor p a) (g : signal p ((Queue.code p).row w) u=true)
    (h : u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true) :
    signalAt a p ((Queue.code p).row w) u=true := by
  rcases (high p w u).mp g with ⟨v,rfl⟩|⟨v,j,r,l,rfl,_⟩
  · exact shallow b (.reset v) (by decide) g
  by_cases d : j+1≤3
  · exact shallow b (.photo v j r l) d g
  have c : day p v j r%3=if r then 2 else 1 := signs ..
  have f := h.resolve_left (by cases r <;> simp at c <;> omega)
  exact deep l (by omega) g (firstSince l f)

theorem state (b : Anchor p a) (w : Word) (u : Nat) :
    armed (signalAt a p ((Queue.code p).row w)) u=
    armed (signal p ((Queue.code p).row w)) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [armed,armed,ih]
    split
    · rename_i h
      rw [if_pos (subset h)]
    rename_i h
    split
    · rename_i y
      have e : ¬(u%3=0 ∨ armed (signal p ((Queue.code p).row w)) u=true) :=
        fun q => h (keep b y q)
      rw [not_or] at e
      rw [decide_eq_false e.1,Bool.eq_false_iff.mpr e.2]
    rfl

theorem sameReports (b : Anchor p a) (w : Word) (u : Nat) :
    fires (signalAt a p ((Queue.code p).row w)) u=
    fires (signal p ((Queue.code p).row w)) u := by
  simp only [fires,state b]
  cases h : armed (signal p ((Queue.code p).row w)) u with
  | false => rfl
  | true =>
    have e : signalAt a p ((Queue.code p).row w) u=signal p ((Queue.code p).row w) u :=
      Bool.eq_iff_iff.mpr ⟨subset,fun y => keep b y (.inr h)⟩
    rw [e]

theorem result (b : Anchor p a) (w : Word) (cut : Nat) :
    (∃u,cut<u ∧ fires (signalAt a p ((Queue.code p).row w)) u=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [sameReports b]
  exact resultAt p w cut

theorem generic (p : CTS.Program) (w : Word) (cut : Nat) :
    let a := Queue.stop p-(panel p).source
    (∃u,cut<u ∧ fires (signalAt a p ((Queue.code p).row w)) u=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) :=
  result (endBit p) w cut

end Rule30.TrackFlag.Glide
