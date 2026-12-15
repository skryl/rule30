import Rule30.CompassGrowthChoiceWire

/-!
Both branches occur at every level of one trajectory. Every selected
direction bit is physically reused on the next visit, including when
a new level takes over.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame add)

variable (d : Deck)

/-- A partial first leg permits an arbitrary initial split. -/
def opening (y : Nat) : Visit := ⟨0,true,false,d.start+y⟩

theorem combine (v : Visit) (n m : Nat) :
    iterateSource (next d) v (n+m)=iterateSource (next d) (iterateSource (next d) v n) m := by
  induction n generalizing v with
  | zero => simp [iterateSource]
  | succ n ih => simp only [Nat.succ_add,iterateSource,ih]

theorem slide {v : Visit} (n : Nat) (e : v.age+n≤d.finish v.control) :
    iterateSource (next d) v n={v with age:=v.age+n} := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,next,if_neg (by omega)]
    rw [ih (by change v.age+1+n≤d.finish v.control;omega)]
    simp only [show v.age+1+n=v.age+(n+1) by omega]

def Leads (p q : Visit) := ∃ n, iterateSource (next d) p n=q

theorem Leads.trans {d : Deck} {p q r : Visit} (a : Leads d p q) (b : Leads d q r) :
    Leads d p r := by
  obtain ⟨n,e⟩ := a
  obtain ⟨m,f⟩ := b
  exact ⟨n+m,by rw [combine,e,f]⟩

theorem untilTurn {v : Visit} (h : Valid d v) : Leads d v (turn d v) := by
  let m := d.finish v.control-v.age
  have u : v.age+m=d.finish v.control := Nat.add_sub_of_le h.2
  refine ⟨m+1,?_⟩
  rw [combine,slide d _ (Nat.le_of_eq u),u,iterateSource,iterateSource]
  exact if_pos rfl

theorem returns {y : Nat} (h : Valid d (opening d y)) (j : Nat) :
    Leads d (opening d y) (entry d j false false) := by
  induction j with
  | zero => exact untilTurn d h
  | succ j ih =>
    have a := ih.trans (untilTurn d (first d j false false))
    have b := a.trans (untilTurn d (first d j true true))
    have c := b.trans (untilTurn d (first d j false true))
    exact c.trans (untilTurn d (first d (j+1) true false))

theorem testReached {y : Nat} (h : Valid d (opening d y)) (j : Nat) (s : Bool) :
    Leads d (opening d y) (check d j s) := by
  have a := returns d h j
  have b : Leads d (opening d y) (entry d j false s) := by
    cases s
    · exact a
    exact (a.trans (untilTurn d (first d j false false))).trans
      (untilTurn d (first d j true true))
  apply b.trans
  have u : (entry d j false s).age+(d.finish j-d.start)=d.finish j :=
    Nat.add_sub_of_le (d.bounds j).2.1
  refine ⟨d.finish j-d.start,?_⟩
  rw [slide d _ (by rw [u];exact upper d (entry d j false s)),u]
  rfl

theorem paired {y : Nat} (h : Valid d (opening d y)) (j : Nat) :
    let v := opening d y
    ∃ a b, iterateSource (next d) v a=check d j false ∧
      iterateSource (next d) v b=check d j true ∧
      elapsed d v a+d.period (j+1)=elapsed d v b ∧
      frame (row d v) (elapsed d v a)=examine d j false ∧
      frame (row d v) (elapsed d v b)=examine d j true := by
  obtain ⟨a,u⟩ := testReached d h j false
  obtain ⟨b,v⟩ := testReached d h j true
  have e := trajectory d h a
  have f := trajectory d h b
  rw [u] at e
  rw [v] at f
  refine ⟨a,b,u,v,?_,e.2.2.2,f.2.2.2⟩
  have m : time d (opening d y)+elapsed d (opening d y) a=6*d.period j+d.finish j :=
    e.2.2.1
  have n : time d (opening d y)+elapsed d (opening d y) b=8*d.period j+d.finish j :=
    f.2.2.1
  rw [d.double]
  omega

theorem reuse {v : Visit} (h : Valid d v) :
    let r := d.tap v.control
    let x := frame (row d v) 1
    x r=(next d v).out ∧ row d (next d v) r=x r ∧
    ∀ y : Row, (∀ i>r, y i=x i) →
      frame y (cost d v-1) r=y r ∧
      ∀ i>r, frame y (cost d v-1) i=row d (next d v) i := by
  have a := (control d h).2.1
  dsimp only at a ⊢
  rw [(selected d h).1] at a
  have b : row d (next d v) (d.tap v.control)=(next d v).out := by
    have u := (selected d (fresh d h)).2.bit
    rw [next] at u ⊢
    split at u
    · rename_i e
      rw [if_pos e]
      cases o : v.out <;> cases s : v.second <;>
        simp [turn,Visit.control,o,s,entry]
      · exact (current d (first d v.j true true) (d.bounds _).2.1).bit
      · exact (current d (first d (v.j+1) true false) (d.bounds _).2.1).bit
      · exact (current d (first d v.j false false) (d.bounds _).2.1).bit
      exact (current d (first d v.j false true) (d.bounds _).2.1).bit
    rename_i e
    rw [if_neg e]
    exact u
  have f : frame (frame (row d v) 1) (cost d v-1)=row d (next d v) := by
    have g := step d v
    rw [←add,show 1+(cost d v-1)=cost d v by omega,g.2]
  refine ⟨a,b.trans a.symm,?_⟩
  intro y hy
  rw [←f]
  exact Pulse.Path.reuse (by rw [f,b,a]) hy

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
