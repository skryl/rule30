import Rule30.HiddenTilePineHigh

/-! One source edit becomes one literal edit on the full active row,
even after an arbitrary earlier run of Queue jobs. -/
namespace Rule30.HiddenTile.Pine
open Difference.Pivot (detector)

variable {x y z : Row} {s b c : Bool} {j : Int}

theorem Above.tape (h : Above x z j) (a : Entry x j s c false y) (f : Entry z j s c true y) :
    Mast.flip (run x 5492) (j-7157+66)=run z 5492 := by
  have g := h.lift a.2 f.2
  funext i
  rw [Mast.flip]
  by_cases p : j-5492≤i
  · rw [if_neg (by omega),g _ p]
  rw [(lifted a.2 a.1).1 _ (by omega),(lifted f.2 f.1).1 _ (by omega),
    template,template]
  by_cases u : i<j-7157-4321
  · rw [if_pos u,if_pos u,if_neg (by omega)]
  rw [if_neg u,if_neg u]
  simp only [show (i=j-7157+66)=(i-(j-7157)=66) by apply propext;omega]
  exact congrFun (Mast.oneBit false false) _

theorem Above.control (h : Above x z j) (a : Entry x j s false b y) (f : Entry z j s true b y) :
    Mast.flip (run x 1) (j-1)=run z 1 := by
  have u : Below x j (Pine.put j false (Pine.lay (j-1) 5491 (template b (j-7157) y))) := a.2
  have v : Below z j (Pine.put j true (Pine.lay (j-1) 5491 (template b (j-7157) y))) := f.2
  have q : Above x z (j-1) := by
    intro i hi
    by_cases e : j≤i
    · exact h _ e
    rw [u _ (by omega),v _ (by omega),Pine.put,Pine.put,if_neg (by omega),if_neg (by omega),
      show (i-(j-2)).toNat=1 by omega]
    decide
  funext i
  rw [Mast.flip]
  rcases Int.lt_trichotomy i (j-1) with l|e|p
  · rw [if_neg (by omega)]
    exact (u.restore _ l).trans (v.restore _ l).symm
  · rw [if_pos e,e,run,run,run,run,u.emit a.1,v.emit f.1]
    cases s <;> rfl
  rw [if_neg (by omega)]
  exact Difference.Pivot.Port.forward q _ _ (by omega)

theorem tape (s c : Bool) (as es : List Job) :
    let j := atSite (start (count as es)) as.length
    let t := elapsed as.length+5492
    Mast.flip (run (load s (as++(c,false)::es)) t) (j-7157+66)=
      run (load s (as++(c,true)::es)) t := by
  have p := (initial s (as++(c,false)::es)).after.entry
  have q := (initial s (as++(c,true)::es)).after.entry
  have h := relative (es:=(c,false)::es) (ds:=(c,true)::es) s as rfl
  simp only [List.length_append,List.length_cons] at p q h
  dsimp only
  rw [run_add,run_add]
  exact h.tape p q

theorem control (s b : Bool) (as es : List Job) :
    let j := atSite (start (count as es)) as.length
    let t := elapsed as.length+1
    Mast.flip (run (load s (as++(false,b)::es)) t) (j-1)=
      run (load s (as++(true,b)::es)) t := by
  have p := (initial s (as++(false,b)::es)).after.entry
  have q := (initial s (as++(true,b)::es)).after.entry
  have h := relative (es:=(false,b)::es) (ds:=(true,b)::es) s as rfl
  simp only [List.length_append,List.length_cons] at p q h
  dsimp only
  rw [run_add,run_add]
  exact h.control p q

def Live (es : List Job) := ∀ e∈es,e.2=true

theorem opposite (s : Bool) {es : List Job} (l : Live es) :
    result (!s) es=(!result s es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [result,result,update,update,l e (by simp),Bool.and_true,Bool.and_true,
      show ((!s) ^^ e.1)=(!(s ^^ e.1)) by cases s <;> cases e.1 <;> rfl]
    exact ih _ (fun q t => l q (by simp [t]))

theorem decisive (s c : Bool) (as es : List Job) (l : Live es)
    (p : (result s as ^^ c)=true) :
    let x := load s (as++(c,true)::es)
    let j := start (count as es)
    ((∃t,detector.fires (editedRun x j as.length 6 72 t)) ↔ ¬detector.eventually x) ∧
    ((∃t,detector.fires (editedRun x j as.length 790 849 t)) ↔ ¬detector.eventually x) := by
  have g := initial s (as++(c,true)::es)
  have z := opposite true l
  have e : result false es=(!result true es) := z
  dsimp only
  rw [show count as es=(as++(c,true)::es).length by simp [count],g.vetoWriter.existsHit,g.vetoChild.existsHit,encoded,result_append,result,update,p,e]
  cases h : result true es <;> simp [h]

end Rule30.HiddenTile.Pine
