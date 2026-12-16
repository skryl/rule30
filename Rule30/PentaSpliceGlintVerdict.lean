import Rule30.PentaSpliceGlintDecoy

/-! The every-tick Glint alarm is precisely the Chime AND alarm
thirteen ticks later, for ordinary and diagnostic runs. -/
namespace Rule30.Penta.Splice.Glint
open Chime (Source)
set_option Elab.async false
variable {z : Tape} {m : Nat → Row} {c : Nat → Bool} {i t : Nat}

theorem Guided.delay (h : Guided m z c)
    (s : Chime.Sync m (fun j => ((z.code j).1,c j))) (t : Nat) :
    walker.alarm m t=true ↔ ∃j,t=j+13 ∧ Chime.alarm Chime.Trials.test m j=true := by
  rw [h.signal]
  constructor
  · rintro ⟨k,e,a,b⟩
    refine ⟨65*k+13,by omega,(s.sounds _ _).mpr ⟨k,rfl,?_⟩⟩
    simp [Chime.Trials.test,a,b]
  rintro ⟨j,e,w⟩
  obtain ⟨k,l,q⟩ := (s.sounds _ _).mp w
  simp only [Chime.Trials.test,Bool.and_eq_true] at q
  exact ⟨k,by omega,q⟩

theorem delayed (z : Tape) (d : Bool) (t : Nat) :
    walker.alarm (run (z.begin d)) t=true ↔
      ∃j,t=j+13 ∧ Chime.alarm Chime.Trials.test (run (z.begin d)) j=true :=
  (normal z d).delay (Chime.normal z d) t

def First (m : Nat → Row) (t : Nat) :=
  (∀j,j<t → walker.alarm m j=false) ∧ walker.alarm m t=true

theorem first (z : Tape) (d : Bool) (t : Nat) :
    First (run (z.begin d)) (t+13) ↔
      Chime.First Chime.Trials.test (run (z.begin d)) t := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨j,l,w⟩ := (delayed _ _ _).mp h
    rw [show j=t by omega] at w
    refine ⟨?_,w⟩
    intro k r
    cases q : Chime.alarm Chime.Trials.test (run (z.begin d)) k
    · rfl
    have e := (delayed _ _ (k+13)).mpr ⟨k,rfl,q⟩
    rw [g _ (by omega)] at e; contradiction
  rintro ⟨g,h⟩
  refine ⟨?_,(delayed _ _ _).mpr ⟨t,rfl,h⟩⟩
  intro k r
  cases q : walker.alarm (run (z.begin d)) k
  · rfl
  obtain ⟨j,l,w⟩ := (delayed _ _ _).mp q
  rw [g _ (by omega)] at w;contradiction

theorem compiled (u : Source) (e : u.test=Chime.Trials.test) (d : Bool) :
    let x := (u.tape.compile 0 u.r (fun w => w.headD false)).row [d]
    (Halts CTS.next CTS.halted (u.start d) ↔ ∃t,walker.alarm (run x) t=true) ∧
    (∀k, First (run x) (65*k+26) ↔
      (∀j,j<2*(k+1) → ¬CTS.halted (u.atStep d j)) ∧
      CTS.halted (u.atStep d (2*(k+1)))) := by
  rw [u.loop.built]
  constructor
  · rw [u.empties,e]
    constructor
    · rintro ⟨j,q⟩
      exact ⟨j+13,(delayed _ _ _).mpr ⟨j,rfl,q⟩⟩
    rintro ⟨t,q⟩
    obtain ⟨j,_,l⟩ := (delayed _ _ _).mp q
    exact ⟨j,l⟩
  intro k
  rw [show 65*k+26=65*k+13+13 by omega,first,←u.beginEmpty d k,e]
  rfl

open Chime.Trials (silent tape late ongoing)

theorem silentRun (t : Nat) : walker.alarm (run (silent.begin false)) t=false := by
  cases q : walker.alarm (run (silent.begin false)) t
  · rfl
  obtain ⟨j,_,v⟩ := (delayed _ _ _).mp q
  rw [Chime.Trials.quiet] at v;contradiction

theorem repeating (n t : Nat) :
    walker.alarm (run ((tape n).begin false)) t=true ↔ ∃k,n≤k ∧ t=195*k+156 := by
  rw [delayed]
  constructor
  · rintro ⟨j,l,e⟩
    obtain ⟨k,a,b⟩ := (Chime.Trials.repeatSignal _ _).mp e
    exact ⟨k,a,by omega⟩
  rintro ⟨k,a,b⟩
  exact ⟨65*(3*k+2)+13,by omega,(Chime.Trials.repeatSignal _ _).mpr ⟨k,a,rfl⟩⟩

theorem flipped (n t : Nat) :
    walker.alarm (Chime.Trials.film n) t=true ↔ ∃k,n≤k ∧ t=195*k+156 := by
  rw [Chime.Trials.film,(edited silent false (3*n) true).delay (Chime.Trials.sync n)]
  constructor
  · rintro ⟨j,l,e⟩
    obtain ⟨k,a,b⟩ := (Chime.Trials.reports _ _).mp e
    exact ⟨k,a,by omega⟩
  rintro ⟨k,a,b⟩
  exact ⟨65*(3*k+2)+13,by omega,(Chime.Trials.reports _ _).mpr ⟨k,a,rfl⟩⟩

theorem trial (n : Nat) :
    First ((late n).movie false) (195*n+156) ∧
    (∀j,j<6*(n+1) → ¬CTS.halted ((late n).atStep false j)) ∧
    CTS.halted ((late n).atStep false (6*(n+1))) := by
  rw [show 195*n+156=65*(3*n+2)+13+13 by omega,show 6*(n+1)=2*(3*n+2+1) by omega]
  exact ⟨(first _ _ _).mpr (Chime.Trials.hits n),Chime.Trials.actual n⟩

theorem continuing (n k : Nat) :
    let u := ongoing n
    (u.atStep false (6*k+4)).tape.head?=some (decide (n≤k)) ∧
    (walker.alarm (u.movie false) (195*k+156)=true ↔ n≤k) := by
  rw [show 6*k+4=2*(3*k+2) by omega]
  refine ⟨(Chime.Trials.authentic n k).1,?_⟩
  change walker.alarm (run ((tape n).begin false)) _=true ↔ n≤k
  rw [repeating]
  exact ⟨by rintro ⟨j,a,b⟩;omega,fun g => ⟨k,g,rfl⟩⟩

end Rule30.Penta.Splice.Glint
