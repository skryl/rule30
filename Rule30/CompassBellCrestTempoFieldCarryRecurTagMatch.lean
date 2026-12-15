import Rule30.CompassBellCrestTempoFieldCarryRecurTagLive

/-! Every occupied second command in phase 25 has an exact
stationary witness. The marked bit occurs one tick after its first
launch, and the stationary report finishes 39,418 ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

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

theorem blockHead (a b : Bool) (i : Nat) (h : (block a b)[i]?=some true) :
    i=0 ∨ i=1 := by
  by_cases g : i<2
  · omega
  rw [block,List.getElem?_append_right (by simpa using Nat.le_of_not_lt g),z] at h
  by_cases l : i-[a,b].length<(if b then 30 else 14)
  · rw [List.getElem?_eq_getElem (by rw [List.length_replicate];exact l),List.getElem_replicate] at h
    contradiction
  rw [List.getElem?_eq_none (by rw [List.length_replicate];omega)] at h
  contradiction


theorem atOne (w : Word) (k : Nat) :
    target.marked (go (start w) (date w k+1)) ↔ (current w k&&menu w k)=true := by
  obtain ⟨_,_,p,b⟩ := consecutive w k
  constructor
  · intro h
    have f : phase (current w k)+1=25 := p.symm.trans (congrArg Fin.val h.1)
    have q : menu w k=true := Option.some.inj (b.symm.trans h.2)
    rw [q]
    cases r : current w k <;> simp [phase,bias,r] at f ⊢
  intro h
  rw [Bool.and_eq_true] at h
  rw [h.1] at p
  exact ⟨Fin.ext p,b.trans (congrArg some h.2)⟩

theorem active (w : Word) (i : Nat) (h : target.marked (go (start w) i)) :
    ∃k,i=date w k+1 := by
  have l : begin w≤i := Nat.le_of_not_gt (fun g => (written w).2 i g h)
  obtain ⟨k,d,e⟩ := window w i l
  obtain ⟨v,p⟩ := heads w k
  rw [date] at e
  have z := h.2
  rw [show i=date w k+(i-date w k) by omega,plus,p,
    fromTape _ _ _ (by rw [List.length_append];simp only [piece,block,
      List.length_append,List.length_cons,List.length_nil] at *;omega)] at z
  have q : (block (current w k) (menu w k)).length=(piece (menu w k)).length := by
    simp [block,piece]
  rw [List.getElem?_append_left (by omega)] at z
  rcases blockHead _ _ _ z with g|g
  · rw [show i=date w k by omega] at h
    have y := (consecutive w k).1
    have f : phase (current w k)=25 := y.symm.trans (congrArg Fin.val h.1)
    cases r : current w k <;> simp [phase,bias,r] at f
  exact ⟨k,by omega⟩

def seed (w : Word) := initial (menu w) false
def reports (x : Row) (t : Nat) := ∃u,signal (run x) u ∧ t=u+period+31290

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
    exact ⟨k+1,(sample w _).mp e,by rw [p _ e];unfold anchor period;omega⟩
  rintro ⟨k,h,rfl⟩
  have a := (sample w k).mpr h
  cases k with
  | zero => rw [seed,answer,state] at a;contradiction
  | succ k =>
    exact ⟨anchor k+45,g.report.mpr ⟨k,rfl,a⟩,by rw [p _ a];unfold anchor period;omega⟩

theorem detects (w : Word) :
    (∃t,reports (seed w) t) ↔ Halts CTS.next target.marked (start w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,p,_⟩ := (occurrence w t).mp h
    exact ⟨_,p⟩
  rintro ⟨i,h⟩
  obtain ⟨k,rfl⟩ := active w i h
  exact ⟨_,(occurrence w _).mpr ⟨k,h,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
