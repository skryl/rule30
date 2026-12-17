import Rule30.TrackPairReadSnapshotCurrent

/-! Exact cost and halting theorem for a fixed detector on the
trimmed current row. Length is metadata. The detector has no access
to a starting width, a tick number or any past row. -/
namespace Rule30.TrackPairRead.Snapshot.Width
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem fits (p : CTS.Program) (width n : Nat) (h : schedule p width=some n) :
    (Queue.stop p).toNat+3+n≤width := by
  let s := (width-(Queue.stop p).toNat-3)/2
  have a : 0<s := by
    by_cases b : s=0
    · simp only [schedule,←show s=(width-(Queue.stop p).toNat-3)/2 from rfl,b] at h
      have f : select p 0=none := by
        cases y : select p 0 with
        | none => rfl
        | some m =>
          obtain ⟨e,d,_⟩ := (selected ..).mp y
          have := TrackFlag.Walk.window p e
          omega
      simp [f] at h
    omega
  have l : n≤s := by
    unfold schedule at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · rename_i g
      obtain rfl := Option.some.inj h
      exact Nat.le_trans g (Nat.le_trans (Nat.log2_le_self _) (Nat.log2_le_self _))
    contradiction
  unfold s at *
  omega

theorem interval (p : CTS.Program) (bits : Word) (n : Nat) (h : schedule p bits.length=some n) :
    currentRow p bits=true ↔ ∀k, k<n → bits[(Queue.stop p).toNat+3+k]?=some false := by
  have f := fits p _ _ h
  have r : 0≤Queue.stop p := by unfold Queue.stop;omega
  simp only [currentRow,h,reads,zeros]
  constructor
  · intro a k l
    have b := a (-3-↑k) (by omega) (by omega)
    rw [extract,dif_pos (by omega)] at b
    rw [show (Queue.stop p).toNat+3+k=(Queue.stop p-(-3-↑k)).toNat by omega,
      List.getElem?_eq_getElem (by omega)]
    exact congrArg some b
  intro a i l u
  have b := a (-3-i).toNat (by omega)
  rw [show (Queue.stop p).toNat+3+(-3-i).toNat=(Queue.stop p-i).toNat by omega,
    List.getElem?_eq_getElem (by omega)] at b
  rw [extract,dif_pos (by omega)]
  exact Option.some.inj b

theorem safe (p : CTS.Program) (w : Word) (t : Nat) (h : currentRow p (newest p w t)=true) :
    Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨e,_,_,b,_⟩ := (atWidth ..).mp ((accepts ..).mp h).2
  exact (stopWord ..).mp ⟨TrackFlag.Walk.plan p e,b⟩

/-- Both existential and arbitrarily late acceptance include the
initialization case. The fixed table is independent of the instance. -/
theorem reduction (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    let yes := fun t => currentRow Fixed.source (newest Fixed.source w t)=true
    ((∃t,yes t) ↔ Two.CM.Terminates p s) ∧
    (∀b,(∃t,b<t ∧ yes t) ↔ Two.CM.Terminates p s) := by
  refine ⟨⟨?_,?_⟩,universality p s⟩
  · rintro ⟨t,h⟩
    exact (Two.CM.partialRun p s).mp ((Two.CM.correct p s).mp
      ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).mp (safe _ _ t h)))
  intro l
  obtain ⟨t,_,h⟩ := (universality p s 0).mpr l
  exact ⟨t,h⟩

end Rule30.TrackPairRead.Snapshot.Width
