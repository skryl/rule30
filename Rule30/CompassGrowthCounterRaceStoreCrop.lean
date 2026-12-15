import Rule30.CompassGrowthCounterRaceStoreSim

/-!
Only the finite interval from site 6 through the supplied blank
bound is observed. Both sides of that crop may be overwritten.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def crop (w : Row) (cap : Int) : Row :=
  fun j => if 6≤j ∧ j≤cap then w j else false

variable {p s m y i t : Nat} {prev : Option (Fin 13)} {z : Row} {cap : Int}

theorem cropped (a : Pass p s m y prev z) (g : edge p+↑t≤cap) :
    let w := run z t
    let v := crop w cap
    debit p v cap=debit p w cap ∧ amount p v cap=amount p w cap := by
  let w := run z t
  let v := crop w cap
  let b := edge p+↑t
  have c : 6≤b := by dsimp [b,edge,head];omega
  have f (k : Int) (l : 6≤k) : v k=w k := by
    dsimp [v,crop,w]
    split
    · rfl
    exact (a.high.after _ _ (by omega)).symm
  have r : trim v cap=b := by
    let n := (cap-b).toNat
    have u : cap-↑n=b := by dsimp [n,b];omega
    rw [trim,found (v:=n) (by omega) (by omega) (by rw [u,f _ c];exact top a _)
      (fun k _ h => by rw [f _ (by omega)];exact a.high.after _ _ (by unfold b at *;omega))]
    exact u
  have q : trim w cap=b := trimmed a g
  have d : bitAt v b=bitAt w b := by
    funext j;exact locality v w b j 6 (fun k l => f k (by omega))
  have e : valid v b=valid w b := by
    funext o h k j
    rw [valid,valid,d]
  have l : limitBit p v b=limitBit p w b := by
    funext h k j
    simp only [limitBit,e]
  have u : locate v b=locate w b := by
    have x : scan v b=scan w b := by funext j;rw [scan,scan,d]
    rw [locate,locate,x]
  have a' : token p v cap=token p w cap := by
    funext j
    simp only [token,r,q,digit,cursor,u,entry,l,d]
  change debit p v cap=debit p w cap ∧ amount p v cap=amount p w cap
  rw [debit,debit,r,q,a']
  simp [credits,d,amount,a']

theorem finiteRead (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    let v := crop (run z (date p m y i)) cap
    debit p v cap=decide (i<y/13) ∧ amount p v cap=y/13-i := by
  exact ⟨(cropped a g).1.trans (readDebit a h q e g),(cropped a g).2.trans (balance a h q e g)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
