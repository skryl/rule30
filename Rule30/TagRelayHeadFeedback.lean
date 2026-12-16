import Rule30.TagRelayHeadEdit

/-! A one-cell change can cancel any one of the three pending words,
or a whole newly generated 001 arbitrarily late on the live branch.
All runs use the same installed program, and each edited orbit resumes
ordinary Rule 30 immediately. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Ivy.Fifo (Word)
open Serial (finalDetector)

variable {x : Row} {a b c v : Bool} {ds : Word} {n k j : Nat}

def firstDigit (i : Value) (q : Fin 3) := [Hub.first i,Hub.second i,Hub.third i][q.val]!

theorem Ready.first (g : Ready x a b c ds n) (h : older ds) (q : Fin 3) (l : q.val<n) :
    Stock.pin x q.val=firstDigit (triple a b c) q := by
  obtain ⟨z,w,r⟩ := source.early a b c ds
  rw [g.pin h l]
  have e := digits a b c
  have d : q=0 ∨ q=1 ∨ q=2 := (by decide : ∀u : Fin 3,u=0 ∨ u=1 ∨ u=2) _
  rcases d with rfl|rfl|rfl
  · exact z.trans e.1.symm
  · exact w.trans e.2.1.symm
  exact r.trans e.2.2.symm

private theorem earlier (i : Value) (q : Fin 3) (v : Bool) (ds : Word) (l : j<q.val) :
    read ds j (mem ds i j)=read ds j (mem ds (renew i q v) j) := by
  rw [read,read,if_neg (by omega),if_neg (by omega),←pack i]
  have e : j=0 ∨ j=1 := by omega
  rcases e with rfl|rfl
  · change Hub.first (triple _ _ _)=Hub.first (renew _ q v)
    rw [renew,(digits _ _ _).1,(digits _ _ _).1,if_neg (by intro g;subst q;contradiction)]
  rw [renew,mem.one,mem.one,(digits _ _ _).1,(digits _ _ _).1,if_neg (by intro g;subst q;contradiction)]
  exact (digits _ _ _).2.1.symm

theorem Ready.substitute (g : Ready x a b c ds n) (h : older ds) (q : Fin 3) (l : q.val<n)
    (v : Bool) (u : j<n) :
    edited x q.val v (period*j+66987) 1184=
      showHead (Ivy.Fifo.line program (wordFor (renew (triple a b c) q v) ds) j) := by
  let i := triple a b c
  let w := renew i q v
  have e := actual (Hub.first w) (Hub.second w) (Hub.third w) h j
  rw [pack] at e
  change _=showHead (source (Hub.first w) (Hub.second w) (Hub.third w) ds j)
  rw [←e]
  rcases Nat.lt_trichotomy j q.val with b|rfl|b
  · rw [edited,Stock.edit,if_pos (by unfold period;omega),run_add,←earlier i q v ds b]
    exact present ((Stock.Ready.atTurn g (Nat.le_of_lt u)).round u)
  · rw [edited,Stock.edit,if_neg (by omega),Nat.sub_self,run,Stock.latch,Hub.replace,
      if_pos (by decide),read,if_neg (by omega)]
    change v=Hub.first (mem ds w q.val)
    have d : q=0 ∨ q=1 ∨ q=2 := (by decide : ∀u : Fin 3,u=0 ∨ u=1 ∨ u=2) _
    unfold w
    rcases d with rfl|rfl|rfl
    · exact (digits v _ _).1.symm
    · change v=Hub.first (mem ds (renew i 1 v) 1)
      rw [renew,mem.one,(digits _ _ _).1];rfl
    change v=Hub.first (mem ds (renew i 2 v) 2)
    rw [renew,mem.two,(digits _ _ _).1];rfl
  exact (changedFirst g q l v).read b u

def due (q : Fin 3) := if q=2 then 13 else 7

theorem Ready.cancel (g : Ready x true true true ds n) (h : older ds)
    (l : startOf ds+13≤n) (q : Fin 3) (t : Nat) :
    Stock.pin x q.val=true ∧
    (finalDetector.fires (edited x q.val false t) ↔ t=anchor n) ∧
    (edited x q.val false t sensor≠run x t sensor ↔
      ∃m,startOf ds+due q≤m ∧ m≤n ∧ t=mark m) := by
  have d : q.val<n := by unfold startOf at l;omega
  have f := changedFirst g q d false
  have e : ∀p : Fin 3,let i := renew (triple true true true) p false
      live (Hub.first i) (Hub.second i) (Hub.third i)=false ∧
      lifetime (Hub.first i) (Hub.second i) (Hub.third i)=due p ∧ i≠4 := by decide +kernel
  obtain ⟨z,r,w⟩ := e q
  have b : ∀m,mem ds (renew (triple true true true) q false) m=4 ↔ startOf ds+due q≤m := by
    intro m
    let i := renew (triple true true true) q false
    have a := mem.zero ds (Hub.first i) (Hub.second i) (Hub.third i) m
    rw [pack,z,r] at a
    simpa [i,w] using a
  refine ⟨(g.first h q d).trans ((by decide :
    ∀p : Fin 3,firstDigit (triple true true true) p=true) q),?_,?_⟩
  · rw [f.final h l,wordFor,halting _ _ _ h,z,and_iff_left rfl]
  rw [f.losses (mem.live ds (by decide))]
  apply exists_congr
  intro m
  rw [b]
  have : 7≤due q := (by decide : ∀u : Fin 3,7≤due u) _
  omega

def againAt (ds : Word) (j : Nat) := startOf ds+(8+3*j)

theorem Ready.generatedOne (g : Ready x a b c ds n) (h : older ds) (u : live a b c=true)
    (l : againAt ds j<n) :
    Stock.pin x (againAt ds j)=true ∧ source a b c ds (againAt ds j)=[true] ∧
      source a b c ds (againAt ds j+1)=[false,false,true] := by
  obtain ⟨v,w⟩ := again a b c u j
  have z : source a b c ds (againAt ds j)=[true] := by
    rw [againAt,←queue _ _ _ h,v,book,if_neg (by omega)]
    rfl
  rw [g.pin h l,source.step,z,againAt,issuedRule h,w]
  exact ⟨rfl,rfl,rfl⟩

theorem Ready.quench (g : Ready x a b c ds n) (u : live a b c=true)
    (l : againAt ds j<n) : Merged x ds n (triple a b c) 4 (againAt ds j) false := by
  have r := suffix ds (8+3*j)
  have d := changed g l r false
  have e : mem ds (triple a b c) (againAt ds j)=0 := by
    rw [againAt,mem.released,(again _ _ _ u _).1]
  have w : advance (mode (8+3*j)) (replaceFirst 0 false)=4 := by
    rw [canonical _ (by omega),(again _ _ _ u _).2]
    rfl
  rw [Merged,poked,mem.empty]
  rw [show Stock.value (script ds) (triple a b c) (againAt ds j)=0 from e] at d
  exact (show advance (mode (8+3*j)) (replaceFirst 0 false)=4 from w) ▸
    (show Stock.Change x (script ds) n (triple a b c) (againAt ds j) 66987
      (Stock.latch x (againAt ds j) false) (Stock.splice (script ds) (triple a b c)
        (againAt ds j) (advance (mode (8+3*j)) (replaceFirst 0 false))) from d)

theorem Ready.feedback (g : Ready x a b c ds n) (h : older ds)
    (u : live a b c=true) (l : againAt ds j<n) (t : Nat) :
    let k := againAt ds j
    Stock.pin x k=true ∧ source a b c ds k=[true] ∧ source a b c ds (k+1)=[false,false,true] ∧
    ¬ detector.fires (run x t) ∧
    (detector.fires (edited x k false t) ↔ ∃m,k<m ∧ m≤n ∧ t=anchor m) ∧
    (finalDetector.fires (edited x k false t) ↔ t=anchor n) ∧
    (edited x k false t sensor≠run x t sensor ↔ ∃m,k<m ∧ m≤n ∧ t=mark m) := by
  obtain ⟨z,r,w⟩ := g.generatedOne h u l
  have e := g.quench u l
  have v := mem.live ds u
  refine ⟨z,r,w,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨m,_,_,b⟩ := (Stock.Ready.spatial g _).mp a
    exact v m b
  · rw [e.spatial]
    apply exists_congr
    intro m
    rw [mem.empty]
    split
    · simp [v m,show ¬againAt ds j<m by omega]
    simp [show againAt ds j<m by omega]
  · rw [edited,Stock.Change.finalSpatial e,poked.after _ _ _ l,mem.empty,and_iff_left rfl]
  simp only [e.losses v,mem.empty,and_true]

end Rule30.TagRelay.Head
