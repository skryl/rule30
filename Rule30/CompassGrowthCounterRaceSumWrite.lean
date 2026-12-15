import Rule30.CompassGrowthCounterRaceSumLate

/-!
At X visits the label, its finite residues and the present
suffix suffice to choose the next instruction. Deleting any
still-unspent INC X reverses the debit. Either remove that
credit on its actual write tick or flip the corresponding single
site of the current row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum

def choose (p : Nat) (s r : Fin 13) (first : Bool) (w : Row) (b : Int) : Label p :=
  if debit p w b then .upY s r
  else if first then .bonus else adjustPC (sign s r) (count s r)

def listen (p y i : Nat) (w : Row) (b : Int) : Label p :=
  choose p (phase y) (phase i) (decide (i=0)) w b

variable {p s m y i j : Nat} {r : Option (Fin 13)} {z w : Row}

theorem chosen (a : Pass p s m y r z) (q : hit (phase y)=false)
    (e : i≤y/13) {cap : Int} (g : edge p+↑(date p m y i)≤cap) :
    (Two.step (program p) (back p y i)).pc=listen p y i (run z (date p m y i)) cap := by
  rw [direct a q e g,listen,choose,route,readDebit a q e g]
  by_cases h : i<y/13
  · rw [decide_eq_true h,if_pos rfl,if_pos rfl];rfl
  have f : i=y/13 := by omega
  subst i
  simp only [decide_eq_false h,decide_eq_true_eq,Bool.false_eq_true,if_false]
  split <;> rfl

theorem veto (a : Pass p s m y r z) (e : i+j<y/13)
    (h : Rightmost w (run z (date p m y i)) (6+↑(age i j))) :
    debit p w (edge p+↑(date p m y i))=false := by
  let b := edge p+↑(date p m y i)
  have q : 6+↑(age i j)<b := by dsimp [b,edge,head,date,visit,refill,age];omega
  have g : w b=true := (h.2 _ q).trans (top a _)
  have t : trim w b=b := by
    rw [trim,found (v:=0) (by omega) (by omega) (by simpa using g) (by intros;omega)]
    simp
  have x : bitAt w b (age i j)=false := by
    have u := age_eq a.stage.room.1 p (Nat.le_of_lt e)
    dsimp [b]
    rw [←u] at h ⊢
    exact Interlock.miss a.high (by unfold edge head;omega) h (stored a (by omega))
  have c : credits p w b=false := by
    apply decide_eq_false
    intro all
    have v := a.stage.room.1
    unfold alignment at v
    have y' := all ⟨2*i+j,by dsimp [b,edge,head,date,visit,refill];omega⟩
      (by dsimp [due,b,date,visit,refill,age];omega)
    dsimp only at y'
    rw [show age 0 (2*i+j)=age i j by unfold age;omega,x] at y'
    contradiction
  change debit p w b=false
  rw [debit,t,c,Bool.false_and]

theorem erase (a : Pass p s m y r z) (e : i+j<y/13) :
    debit p (erased z p m y i j) (edge p+↑(date p m y i))=false := by
  apply veto a e
  rw [←age_eq a.stage.room.1 p (Nat.le_of_lt e),run_add,erased]
  apply Rightmost.after
  exact ⟨by rw [Growth.replace,if_pos rfl,stored a (Nat.le_of_lt e)];decide,
    fun k l => by rw [Growth.replace,if_neg (by omega)]⟩

theorem single (a : Pass p s m y r z) (e : i+j<y/13) :
    debit p (flip (run z (date p m y i)) (6+↑(age i j))) (edge p+↑(date p m y i))=false := by
  apply veto a e
  exact ⟨by simp [flip,Growth.replace],
    fun k l => by rw [flip,Growth.replace,if_neg (by omega)]⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
