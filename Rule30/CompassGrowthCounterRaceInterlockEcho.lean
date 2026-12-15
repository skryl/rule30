import Rule30.CompassGrowthCounterRaceInterlockLate

/-!
The site-six write on the diverging instruction is still
observable at every positive refill of the continuing input.
On the halted input these are diagnostic reads only. Its table
has no further instructions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock

variable {a z : Row} {t b cap : Int} {p y q i : Nat}

theorem miss {d u : Nat} (c : Blank z b) (l : 6≤b+↑u)
    (r : Rightmost a (run z (u+d)) (6+↑d)) (e : run z u 6=true) :
    bitAt a (b+↑(u+d:Nat)) d=false := by
  let x := Growth.replace (run z u) 6 false
  have h : Blank x (b+↑u) := by
    intro j f
    rw [show x=Growth.replace (run z u) 6 false by rfl,Growth.replace,if_neg (by omega)]
    exact c.after _ _ f
  have w : Rightmost x (run z u) 6 :=
    ⟨by dsimp [x,Growth.replace];rw [e];decide,
      fun j f => by dsimp [x,Growth.replace];rw [if_neg (by omega)]⟩
  have g := w.after d
  rw [run_add] at r
  rw [bitAt,locality a (run x d) _ d 6,Int.natCast_add,←Int.add_assoc,recover h]
  · simp [x,Growth.replace]
  intro j f
  by_cases o : j=6+↑d
  · subst j;exact (by decide : ∀ x y z : Bool,x≠z → y≠z → x=y) _ _ _ r.1 g.1
  exact (r.2 _ (by omega)).trans (g.2 _ (by omega)).symm

theorem history (i : Nat) (h : carry y) :
    let u := visit p (2+y)+1
    let t := date p 2 (y+1) i
    let d := 296+143*i
    let a := run (row p p y) t
    let z := run (row p p (y+1)) t
    let bound := edge p+↑t
    u+d=t ∧ Rightmost a z (6+↑d) ∧ bitAt a bound d=false ∧ bitAt z bound d=true := by
  dsimp only
  have f := sync p (2+y)
  have r := (pair_rightmost p p h).after (date p 2 (y+1) i)
  have v : visit p (2+y)+1+(296+143*i)=date p 2 (y+1) i := by
    unfold carry at h
    unfold date visit refill;omega
  rw [show (-9:Int)-↑(time p (2+y))+↑(date p 2 (y+1) i)=6+↑(296+143*i:Nat) by omega] at r
  refine ⟨v,r,?_⟩
  have n : ¬carry (y+1) := by unfold carry at *;omega
  have g := Store.start p (y+1)
  have e : run (row p p (y+1)) (visit p (2+y)+1) 6=true := by
    rw [row,if_neg n,run]
    obtain ⟨_,l,x,m⟩ := ordinary g (k:=y) (by omega)
    change localRule _ _ _=true
    rw [show (6:Int)-1=5 by decide,show (6:Int)+1=7 by decide,l,x,m];rfl
  have c : Blank (row p p (y+1)) (edge p) := by rw [row,if_neg n];exact g.high
  rw [←v] at r ⊢
  exact ⟨miss c (by unfold edge head;omega) r e,
    by rw [bitAt,Store.read c rfl];exact e⟩

theorem echo (p q : Nat) (b : i≤q) :
    let y := 13*q+12
    let t := date p 2 (y+1) i
    let a := run ((encoding p).row (Growth.input p y)) t
    let z := run ((encoding p).row (Growth.input p (y+1))) t
    let bound := edge p+↑t
    Rel p (back p (q+1) i) z ∧
    debit p a bound=false ∧ debit p z bound=true ∧ amount p z bound=q+1-i := by
  let y := 13*q+12
  have h : carry y := by dsimp [carry,y];omega
  have n : ¬carry (y+1) := by unfold carry at *;omega
  have l : (y+1)/13=q+1 := by unfold y;omega
  have u : i<(y+1)/13 := by omega
  have c : hit (phase (y+1))=false := by
    rw [show phase (y+1)=phase 0 by apply Fin.ext;dsimp [phase,y];omega];decide +kernel
  have v := history (p:=p) i h
  have g := Store.start p (y+1)
  have r : Pass p (meet p) 2 (y+1) none (row p p (y+1)) := by
    rw [row,if_neg n];exact g
  let t := date p 2 (y+1) i
  let w := run (row p p y) t
  let bound := edge p+↑t
  have f : 6+↑(296+143*i:Nat)<bound := by dsimp [bound,t,edge,head,date,visit,refill];omega
  have e : trim w bound=bound := by
    have z : w bound=true := (v.2.1.2 bound f).trans (top r _)
    rw [trim,found (v:=0) (by omega) (by omega) (by simpa using z) (by intros;omega)]
    simp
  have j : credits p w bound=false := by
    apply decide_eq_false
    intro all
    have x := all ⟨i,by omega⟩ (by dsimp [due,bound,t,date,visit,age,refill];omega)
    rw [show age 0 i=296+143*i by unfold age;omega,v.2.2.1] at x
    contradiction
  dsimp only
  rw [encoded,encoded,←l]
  refine ⟨.common (.reload r (by omega) c i (by omega)),?_,?_,?_⟩
  · change debit p w bound=false
    rw [debit,e,j,Bool.false_and]
  · exact (readDebit r (by omega) c (by omega) (Int.le_refl _)).trans (decide_eq_true u)
  exact balance r (by omega) c (by omega) (Int.le_refl _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
