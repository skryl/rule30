import Rule30.TrackBeaconLaunchRays

/-!
The stationary alarm is 001001 in increasing site order at −1..4.
No phase, time or projected tape is supplied to it. Its first hit is
strictly after tick 37 on every halting case, including the edited row.
-/
namespace Rule30.TrackBeaconLaunch
open TrackBeaconGrowth (Trial select active west band)
open RingScan
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def alarm : Detector := ⟨-1,[false,false,true,false,false,true],by decide⟩

theorem initialLow (x : Row) (f : alarm.fires x) : x (-1)=false ∧ x 0=false :=
  ⟨f ⟨0,by decide⟩,f ⟨1,by decide⟩⟩

theorem silent (t : Nat) : ¬alarm.fires (run (seed true true) t) := by
  intro h
  have p := initialLow _ h
  change run (seed true true) t (-↑(1:Nat))=false ∧ run (seed true true) t (-↑(0:Nat))=false at p
  rw [steady _ _ (by decide),steady _ _ (by decide)] at p
  have a : ∀ k : Fin 4, ¬(west k.val 1=false ∧ west k.val 0=false) := by decide
  exact (by simpa [west,band] using a ⟨t%4,by omega⟩ : ¬(west t 1=false ∧ west t 0=false)) p

theorem early (a b : Bool) (t : Nat) (l : t<7) : ¬alarm.fires (run (seed a b) t) := by
  have r : ∀ a b : Bool, ∀ s : Fin 7,
      ¬(sampleAt (seed a b) s.val (-1)=false ∧ sampleAt (seed a b) s.val 0=false) := by
    decide +kernel
  have f := r a b ⟨t,l⟩
  simp only [sample_eq] at f
  exact fun h => f (initialLow _ h)

def trace (c : Trial) (t : Nat) (i : Int) :=
  (packed (material c) 116 t).testBit (20+↑t-i).toNat

theorem trace_eq (c : Trial) (t : Nat) (j : Int) (l : 0≤20+↑t-j) (m : 20+↑t-j<116) :
    trace c t j=run (board c) t j := by
  rw [trace,fast _ _ _ _ (by omega),← run_eq,atTime,Cascade.frame,observed]
  congr 1
  omega

def delay (c : Trial) : Nat := match c.val with
  | 0 => 84
  | 1 => 62
  | 2 => 42
  | 3 => 0
  | _ => 74

theorem range (c : Trial) : 30<delay c ∨ active c=true := by revert c;decide

private theorem tested : ∀ c : Trial, ∀ t : Fin 85, t.val≤delay c →
    ((∀ j : Fin alarm.pattern.length,trace c t.val (alarm.start+↑j.val)=alarm.pattern.get j)
      ↔ t.val=delay c ∧ active c=false) := by decide +kernel

theorem earliest (c : Trial) (t : Nat) (l : t≤delay c) :
    alarm.fires (run (board c) t) ↔ t=delay c ∧ active c=false := by
  have e : delay c≤84 := by clear l;revert c;decide
  have h := tested c ⟨t,by omega⟩ l
  have v (j : Fin alarm.pattern.length) :
      trace c t (alarm.start+j.val)=run (board c) t (alarm.start+j.val) := by
    have k : j.val<6 := j.isLt
    apply trace_eq <;> simp only [alarm] <;> omega
  change _ ↔ t=delay c ∧ active c=false at h
  simp only [v] at h
  exact h

theorem exact (c : Trial) : alarm.eventually (board c) ↔ active c=false := by
  constructor
  · rintro ⟨t,f⟩
    by_cases e : c.val=3
    · have z : c=select true true := Fin.ext e
      rw [z,(real _ _).1,←run_add] at f
      exact (silent _ f).elim
    exact decide_eq_false e
  exact fun h => ⟨_,(earliest c _ (Nat.le_refl _)).mpr ⟨rfl,h⟩⟩

theorem before (a b : Bool) (t : Nat) (h : t≤7+delay (select a b)) :
    alarm.fires (run (seed a b) t) ↔ t=7+delay (select a b) ∧ (a && b)=false := by
  by_cases l : t<7
  · exact ⟨fun f => (early _ _ t l f).elim,fun e => by omega⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,←(real _ _).1,earliest _ _ (by omega),(real a b).2.2.2,Nat.add_left_cancel_iff]

theorem detects (a b : Bool) :
    alarm.eventually (code.row [a,b]) ↔ Halts CTS.next CTS.halted (source a b) := by
  rw [install,halt]
  constructor
  · rintro ⟨t,h⟩
    cases a <;> cases b <;> first | rfl | exact (silent t h).elim
  exact fun e => ⟨_,(before _ _ _ (Nat.le_refl _)).mpr ⟨rfl,e⟩⟩

end Rule30.TrackBeaconLaunch
