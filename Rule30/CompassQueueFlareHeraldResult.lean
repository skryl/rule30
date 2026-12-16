import Rule30.CompassQueueFlareHeraldEdit

/-! The selector starts on the initial row in every case. It has no
timer for the diagnostic or for the first meeting. The first pulse
closes it permanently, whether or not that pulse passes the test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
set_option Elab.async false

def firstContact (y : Nat → Row) (a : Int) (t : Nat) :=
  Port.pulse (y t) a ∧ ∀ j<t, ¬Port.pulse (y j) a

def accepts (y : Nat → Row) (a : Int) :=
  ∃ t, firstContact y a t ∧ beacon (y t) a=true

def remembers (y : Nat → Row) (a : Int) :=
  ∃ t, firstContact y a t ∧ 24≤t ∧ y (t-24) (a+10)=false

def history (n s : Nat) (x : Row) (u : Nat) :=
  if u<s then run (board n true) u else run x (u-s)

variable {x : Row} {n s t : Nat} {b : Bool}

theorem Result.contact (r : Result x n t b) (h : s≤1230) (j : Nat) :
    firstContact (history n s x) (site n) j ↔ j=s+t := by
  have e : firstContact (history n s x) (site n) (s+t) := by
    refine ⟨?_,?_⟩
    · rw [history,if_neg (by omega),Nat.add_sub_cancel_left]
      exact r.pulse.1
    intro i l
    rw [history]
    split
    · exact (Coupler.FlareMark.catchAt n).2 _ (by omega)
    exact r.pulse.2 _ (by omega)
  constructor
  · intro f
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun u => f.2 _ u e.1))
      (Nat.le_of_not_lt (fun u => e.2 _ u f.1))
  rintro rfl
  exact e

theorem Result.classify (r : Result x n t b) (h : s≤1230) :
    (accepts (history n s x) (site n) ↔ b=true) ∧
    (remembers (history n s x) (site n) ↔ b=true) := by
  have e := r.enough
  have p : beacon (history n s x (s+t)) (site n)=b := by
    rw [history,if_neg (by omega),Nat.add_sub_cancel_left,r.pair]
  have q : (!history n s x (s+t-24) (site n+10))=b := by
    rw [history,if_neg (by omega),show s+t-24-s=t-24 by omega,r.before]
  constructor
  · constructor
    · rintro ⟨j,g,v⟩
      rw [(r.contact h _).mp g,p] at v
      exact v
    exact fun v => ⟨s+t,(r.contact h _).mpr rfl,p.trans v⟩
  constructor
  · rintro ⟨j,g,_,v⟩
    rw [(r.contact h _).mp g] at v
    rw [←q,v];rfl
  intro v
  rw [v,Bool.not_eq_true'] at q
  exact ⟨s+t,(r.contact h _).mpr rfl,by omega,q⟩

theorem onWrite (n : Nat) (u : Fin 16) :
    let y := history n 170 (rewrite n u)
    (accepts y (site n) ↔ u.val=6) ∧ (remembers y (site n) ↔ u.val=6) := by
  simpa only [decide_eq_true_eq] using (four n u).classify (s:=170) (by decide)

theorem onPop (n : Nat) (u : Fin 8) :
    let y := history n 182 (revise n u)
    (accepts y (site n) ↔ u.val=2) ∧ (remembers y (site n) ↔ u.val=2) := by
  simpa only [decide_eq_true_eq] using (three n u).classify (s:=182) (by decide)

theorem unchanged (n : Nat) :
    history n 170 (rewrite n 6)=run (board n true) ∧
    history n 182 (revise n 2)=run (board n true) := by
  have h (s : Nat) : history n s (run (board n true) s)=run (board n true) := by
    funext u
    rw [history]
    split
    · rfl
    rw [←run_add,Nat.add_sub_of_le (by omega)]
  rw [rewrite,revise,show scatter (6 : Fin 16).val ^^^ scatter 6=0 by decide,
    show scatter (2 : Fin 8).val ^^^ scatter 2=0 by decide,identity,identity]
  exact ⟨h _,h _⟩

theorem ordinary (n : Nat) (b : Bool) :
    (accepts (run (board n b)) (site n) ↔ Tower.Sentry.Canal.Refrain.marked b) ∧
    (remembers (run (board n b)) (site n) ↔ Tower.Sentry.Canal.Refrain.marked b) := by
  rw [Tower.Sentry.Canal.Refrain.mark]
  cases b
  · have h := mt (Coupler.FlareMark.rest n false).alarm.mpr (Coupler.FlareMark.silent n)
    exact ⟨iff_of_false (by rintro ⟨t,p,_⟩;exact h ⟨t,p.1⟩) (by decide),
      iff_of_false (by rintro ⟨t,p,_⟩;exact h ⟨t,p.1⟩) (by decide)⟩
  have u := onWrite n 6
  dsimp only at u
  rw [(unchanged n).1] at u
  exact ⟨iff_of_true (u.1.mpr rfl) rfl,iff_of_true (u.2.mpr rfl) rfl⟩

theorem precursor (n : Nat) :
    run (board n true) 1206 (site n+10)=false ∧
    first (Copy.flip (run (board n true) 1206) (site n+10)) (1034+26*n) := by
  have g := (three n 2).before
  change (!run (revise n 2) 1024 (site n+10))=true at g
  rw [revise,show scatter (2 : Fin 8).val ^^^ scatter 2=0 by decide,identity,
    ←run_add,Bool.not_eq_true'] at g
  exact ⟨g,delayed n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Herald
