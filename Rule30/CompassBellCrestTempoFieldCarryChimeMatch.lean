import Rule30.CompassBellCrestTempoFieldCarryChimeLive

/-! The mark is still exactly the high-high pair. An occupied
second head automatically fixes its tag phase branch. No lane
number appears in the stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

theorem fromTape (p : Nat) (w : Word) (i : Nat) (h : i<w.length) :
    (go (cfg p w) i).tape.head?=w[i]? := by
  induction i generalizing p w with
  | zero => cases w <;> rfl
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons] at h
      rw [go,iterateSource,pop,←go,ih _ _ (by rw [List.length_append];omega),
        List.getElem?_append_left (by omega),List.getElem?_cons_succ]


theorem occupied (w : Word) (i : Nat) (l : begin w≤i)
    (h : (go (start w) i).tape.head?=some true) :
    ∃k,i=date w k ∨ i=date w k+1 := by
  obtain ⟨k,d,e⟩ := window w i l
  obtain ⟨v,p⟩ := heads w k
  rw [date] at e
  have g := bounds w k
  have q : (bar (current w k) (menu w k) (lengthAt w k)).length=lengthAt w k := by
    simp [bar,z];omega
  rw [show i=date w k+(i-date w k) by omega,plus,p,
    fromTape _ _ _ (by rw [List.length_append];omega),
    List.getElem?_append_left (by omega)] at h
  refine ⟨k,?_⟩
  by_cases s : i<date w k+2
  · omega
  rw [bar,List.getElem?_append_right (by simp;omega),z,List.getElem?_replicate] at h
  split at h <;> contradiction

theorem atOne (w : Word) (k : Nat) :
    target.marked (go (start w) (date w k+1)) ↔ (current w k&&menu w k)=true := by
  obtain ⟨_,_,p,b⟩ := consecutive w k
  constructor
  · intro h
    have f : basePhase (current w k) (k-w.length)+1=25 := p.symm.trans (congrArg Fin.val h.1)
    have q : menu w k=true := Option.some.inj (b.symm.trans h.2)
    rw [q]
    cases r : current w k <;> simp [basePhase,Tag.phase,bias,r,lane w k q] at f ⊢
  intro h
  rw [Bool.and_eq_true] at h
  rw [h.1,basePhase,lane w k h.2] at p
  exact ⟨Fin.ext p,b.trans (congrArg some h.2)⟩

theorem active (w : Word) (i : Nat) (h : target.marked (go (start w) i)) :
    ∃k,i=date w k+1 := by
  have l : begin w≤i := Nat.le_of_not_gt (fun g => (written w).2 i g h)
  obtain ⟨k,rfl|d⟩ := occupied w i l h.2
  · exact False.elim ((phaseBound _ _).2
      ((consecutive w k).1.symm.trans (congrArg Fin.val h.1)))
  exact ⟨k,d⟩

def seed (w : Word) := Recur.initial (menu w) false
open Recur.Tag (reports)

theorem sample (w : Word) (k : Nat) :
    mark (seed w) k=true ↔ target.marked (go (start w) (date w k+1)) := by
  rw [seed,answer,atOne]
  rfl

theorem occurrence (w : Word) (t : Nat) :
    reports (seed w) t ↔ ∃k,target.marked (go (start w) (date w k+1)) ∧
      t=reply (seed w) k+39418 := by
  have g : Loaded (menu w) 0 (seed w) := (activated (menu w) false).1
  have p (k : Nat) (h : mark (seed w) k=true) :
      reply (seed w) k=period*k+1101 := by
    have a := g.request k
    rw [h] at a
    have r := (Bool.and_eq_true _ _).mp a.symm
    rw [reply,(Loaded.live g k).2,r.1]
    rfl
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨k,rfl,e⟩ := (g.report).mp h
    exact ⟨k+1,(sample w _).mp e,by rw [p _ e];unfold Recur.anchor period;omega⟩
  rintro ⟨k,h,rfl⟩
  have a := (sample w k).mpr h
  cases k with
  | zero => rw [seed,answer,Recur.state] at a;contradiction
  | succ k =>
    exact ⟨Recur.anchor k+45,g.report.mpr ⟨k,rfl,a⟩,by rw [p _ a];unfold Recur.anchor period;omega⟩

theorem detects (w : Word) :
    (∃t,reports (seed w) t) ↔ Halts CTS.next target.marked (start w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,p,_⟩ := (occurrence w t).mp h
    exact ⟨_,p⟩
  rintro ⟨i,h⟩
  obtain ⟨k,rfl⟩ := active w i h
  exact ⟨_,(occurrence w _).mpr ⟨k,h,rfl⟩⟩



end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
