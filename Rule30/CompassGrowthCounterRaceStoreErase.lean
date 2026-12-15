import Rule30.CompassGrowthCounterRaceStoreCredits

/-!
At any positive DEC X, delete one still-unspent INC X at its
actual tick. Equivalently flip just the site of its propagated
rightmost discrepancy in the current row. Both interventions
force the self-locating receiver to return empty, even if the
altered crop would yield a different cursor.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def erased (z : Row) (p m y i j : Nat) :=
  run (Growth.replace (run z (put p m y i j)) 6 false) (age i j)

def flip (z : Row) (k : Int) := Growth.replace z k (!z k)

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row} {cap : Int}

theorem front (a : Pass p s m y prev z) (e : i+j≤y/13) :
    Rightmost (erased z p m y i j) (run z (date p m y i)) (6+↑(age i j)) := by
  rw [←age_eq a.stage.room.1 p e,run_add,erased]
  apply Rightmost.after
  exact ⟨by rw [Growth.replace,if_pos rfl,stored a e];decide,
    fun k l => by rw [Growth.replace,if_neg (by omega)]⟩

theorem gone (a : Pass p s m y prev z) (e : i+j≤y/13) :
    bitAt (erased z p m y i j) (edge p+↑(date p m y i)) (age i j)=false := by
  have g : Blank (Growth.replace (run z (put p m y i j)) 6 false) (edge p+↑(put p m y i j)) := by
    intro k l
    rw [Growth.replace,if_neg (by unfold edge head at l;omega)]
    exact a.high.after _ _ l
  rw [bitAt,erased,←age_eq a.stage.room.1 p e,Int.natCast_add,←Int.add_assoc,recover g,
    Growth.replace,if_pos rfl]

theorem rejected (a : Pass p s m y prev z) (e : i+j≤y/13)
    (g : edge p+↑(date p m y i)≤cap) (w : Row)
    (f : ∀ k≥(6:Int)+↑(age i j),w k=erased z p m y i j k) : debit p w cap=false := by
  let b := edge p+↑(date p m y i)
  have q : 6+↑(age i j)<b := by dsimp [b,edge,head,date,visit,refill,age];omega
  have v : ∀ k≥b,w k=run z (date p m y i) k :=
    fun k l => (f k (by omega)).trans ((front a e).2 _ (by omega))
  have l : trim w cap=b := by
    let n := (cap-b).toNat
    have u : cap-↑n=b := by dsimp [n,b];omega
    rw [trim,found (v:=n) (by omega) (by omega) (by rw [u,v _ (by omega)];exact top a _)
      (fun k _ h => by rw [v _ (by omega)];exact a.high.after _ _ (by unfold b at *;omega))]
    exact u
  have r : credits p w b=false := by
    apply decide_eq_false
    intro all
    have v := a.stage.room.1
    unfold alignment at v
    have u := all ⟨2*i+j,by dsimp [b,edge,head,date,visit,refill];omega⟩
      (by dsimp [due,b,date,visit,refill,age];omega)
    dsimp only at u
    rw [show age 0 (2*i+j)=age i j by unfold age;omega,bitAt,
      locality w _ b (age i j) 6 f] at u
    exact Bool.false_ne_true ((gone a e).symm.trans u)
  rw [debit,l,r,Bool.false_and]

theorem single (a : Pass p s m y prev z) (e : i+j≤y/13)
    (g : edge p+↑(date p m y i)≤cap) :
    debit p (flip (run z (date p m y i)) (6+↑(age i j))) cap=false := by
  apply rejected a e g
  intro k u
  rw [flip,Growth.replace]
  split
  · rename_i h
    subst k
    exact (by decide : ∀ x y : Bool,x≠y → (!y)=x) _ _ (front a e).1
  exact ((front a e).2 _ (by omega)).symm

theorem erase (a : Pass p s m y prev z) (e : i+j≤y/13)
    (g : edge p+↑(date p m y i)≤cap) :
    debit p (erased z p m y i j) cap=false := rejected a e g _ fun _ _ => rfl

theorem intervention (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i+j<y/13) (g : edge p+↑(date p m y i)≤cap) :
    debit p (run z (date p m y i)) cap=true ∧
    debit p (erased z p m y i j) cap=false ∧
    debit p (flip (run z (date p m y i)) (6+↑(age i j))) cap=false := by
  exact ⟨(readDebit a h q (by omega) g).trans (decide_eq_true (by omega)),
    erase a (by omega) g,single a (by omega) g⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
