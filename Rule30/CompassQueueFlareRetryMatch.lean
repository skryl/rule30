import Rule30.CompassQueueFlareRetrySimulation

/-! First moving flag, first successful raw parse and first
fixed detector hit. The moving reader can repeat off strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Edge
open Focus.Path (elapsed)
open Prefix (alarm)

def firstFlag (x : Row) (t : Nat) := Flag (run x t) ∧ ∀ j<t, ¬Flag (run x j)

variable (n : Nat) (a b : Bool) (t : Nat)

theorem timing : firstFlag (board n a b) t ↔
    (a=true ∧ t=0) ∨ (a=false ∧ b=true ∧ t=790) := by
  constructor
  · rintro ⟨h,f⟩
    rw [ordinary] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,rfl,z⟩
    · have l : ¬0<t := fun e => f 0 e ((ordinary ..).mpr (by simp))
      exact .inl ⟨rfl,by omega⟩
    have l : ¬790<t := fun e => f 790 e ((ordinary ..).mpr (by decide))
    exact .inr ⟨rfl,rfl,by omega⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨(ordinary ..).mpr (by simp),fun _ l => False.elim (by omega)⟩
  refine ⟨(ordinary ..).mpr (by decide),?_⟩
  intro j l
  rw [ordinary]
  simp [show j%1024≠790 by omega]

set_option maxRecDepth 5000 in
theorem matchFirst : firstFlag (board n a b) t ↔
    let q := clock n a b
    ∃ i,q.RawReport [0,1] 0 i 0 ∧ (∀ j<i,¬q.RawReport [0,1] 0 j 0) ∧
      t=q.P*elapsed program (input a b) i := by
  rw [timing]
  dsimp only
  constructor
  · intro p
    have f : (a || b)=true := by rcases p with ⟨rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp
    obtain ⟨g,h,_⟩ := firstReport n a b f
    refine ⟨winner a,g,h,?_⟩
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · cases b <;> rfl
    rfl
  rintro ⟨i,g,h,rfl⟩
  rcases (report n a b i).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,by cases b <;> rfl⟩
  cases a
  · exact .inr ⟨rfl,rfl,rfl⟩
  exact False.elim (h 0 (by decide) ((report ..).mpr (by simp)))

theorem returnAfter (g : firstFlag (board n a b) t) :
    t<time n a b ∧ first (board n a b) (time n a b) := by
  rcases (timing ..).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨by unfold time;omega,positive n true b rfl⟩
  exact ⟨by unfold time index;simp;omega,positive n false true rfl⟩

theorem reaches : alarm.eventually (board n a b) ↔ ∃ u,firstFlag (board n a b) u := by
  rw [verdict]
  cases a <;> cases b <;> simp [timing]

set_option maxRecDepth 5000 in
theorem firstChanged :
    first (Copy.flip (board n true false) (site n+32)) (711+26*n) := by
  let y := fuel true false ^^^ 2^32
  have g : Copy.flip (board n true false) (site n+32)=Rounds.install n y :=
    toggle n (j:=32) rfl
  rw [g,show 711+26*n=11*62+11+flightTime n by unfold flightTime;omega]
  exact Rounds.alarm (Rounds.armed n (by unfold y;decide))
    (Rounds.initial n y) (by unfold y;decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Edge
