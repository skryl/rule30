import Rule30.HiddenTileBirchRead

/-! A single edit on a genuine moving tap can change one command
while leaving all other stages intact. This file proves the
geometric transfer to an arbitrary continuation. -/
namespace Rule30.HiddenTile.Birch
open Reed (history)
open Mast (altered)

variable {x y : Row} {a b : Bool} {d j t : Nat}

theorem editCone (x y : Row) (d j t : Nat) (i : Int)
    (g : ∀ k,i-↑t≤k → k≤i+↑t → x k=y k) :
    history x d j t i=history y d j t i := by
  rw [history,history]
  split
  · exact light_cone g
  rename_i l
  apply light_cone
  intro m u v
  have f : run x d m=run y d m := light_cone (fun k p q => g k (by omega) (by omega))
  rw [altered,altered,Mast.flip,Mast.flip,f]

theorem editResume (x : Row) (d j t u : Nat) (l : d≤t) :
    history x d j (t+u)=run (history x d j t) u := by
  rw [history,history,if_neg (by omega),if_neg (by omega),←run_add,
    show t+u-d=t-d+u by omega]

theorem editStep (x : Row) (d j t : Nat) (i : Int) (l : i<0) :
    history x d j (t+1) i=step (history x d j t) i := by
  by_cases p : t<d
  · rw [history,history,if_pos p]
    split
    · rfl
    rw [show d=t+1 by omega,Nat.sub_self,run,altered,Mast.flip,if_neg (by omega)]
    rfl
  rw [editResume _ _ _ _ _ (by omega)]
  rfl

theorem Ready.editAgree (r : Ready x a b y) (d j t : Nat) (i : Int)
    (l : -4712+↑t≤i) (u : i+↑t<4789) :
    history x d j t i=history (Reed.start a b) d j t i := by
  apply editCone
  intro m p q
  rw [r _ (by omega),plant,if_neg (by omega)]

theorem Ready.editSafe (r : Ready x a b y)
    (h : Common (history (Reed.start a b) d j)) : Safe (history x d j) y := by
  refine ⟨?_,?_,fun t _ i l => editStep x d j t i (by omega)⟩
  · intro i g
    have v := r.safe.1 i g
    rw [history]
    split
    · exact v
    rw [show d=0 by omega,Nat.sub_self,run,altered,Mast.flip,if_neg (by omega)]
    exact v
  intro t l k g
  rw [r.editAgree _ _ _ _ (by omega) (by omega)]
  exact pairAt _ h t l k g

theorem Ready.editNext (r : Ready x a b y) (l : d≤4711)
    (h : Common (history (Reed.start a b) d j)) :
    Restart.Matches (history x d j period) y 4800 := by
  rw [period,editResume _ _ _ _ _ l]
  exact Released.next (r.editSafe h).enter

theorem Ready.editQuiet (r : Ready x a b y) (l : d≤4711)
    (h : Common (history (Reed.start a b) d j)) (w : Warm y)
    (g : 4711≤t) (u : t<period) : ¬detector.fires (history x d j t) := by
  rw [show t=4711+(t-4711) by omega,editResume _ _ _ _ _ l]
  exact Released.quiet (r.editSafe h).enter w _ (by unfold period at u;omega)

def Preserves (x : Row) (d j : Nat) (es : List Job) (P : Nat → Prop) :=
  (∀ t,t<period → (detector.fires (history x d j t) ↔ P t)) ∧
  State es (history x d j period) ∧
  ∀ t,detector.fires (history x d j (period+t)) ↔ timeline es t

theorem Ready.transfer {es : List Job} {P : Nat → Prop} (r : Ready x a b (chain es))
    (l : d≤4711) (h : Common (history (Reed.start a b) d j))
    (p : ∀ t,detector.fires (history (Reed.start a b) d j t) ↔ P t)
    (f : ∀ t,P t → t<4711) : Preserves x d j es P := by
  have s : State es (history x d j period) := r.editNext l h
  refine ⟨?_,s,?_⟩
  · intro t g
    by_cases u : t<4711
    · rw [congruent (fun i q v => r.editAgree _ _ _ _ (by omega) (by omega)),p]
    exact iff_of_false (r.editQuiet l h (warm es) (by omega) g) (fun z => u (f t z))
  intro t
  rw [editResume _ _ _ _ _ (by unfold period;omega)]
  exact s.complete t

end Rule30.HiddenTile.Birch
