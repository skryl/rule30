import Rule30.CompassGrowthCounterRaceSumRead

/-!
Every previously possible credit slot is still high. The
consistency check and the full balance use only the present
finite suffix. This includes the last empty refill, when no
further marker is installed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
def debit (p : Nat) (w : Row) (cap : Int) : Bool :=
  credits p w (trim w cap) && token p w cap 0

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row} {cap : Int}

theorem inBook (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (k : Nat) (d : due p (edge p+↑(date p m y i)) k) :
    bitAt (run z (date p m y i)) (edge p+↑(date p m y i)) (age 0 k)=true := by
  let n := refill m y+13*i-(27+13*k)
  have f : visit p n+1+age 0 k=date p m y i := by
    dsimp [due,n,visit,age,date] at d ⊢
    omega
  have g : phase n=phase 1 := by
    have u := a.stage.room.1
    unfold alignment at u
    apply Fin.ext
    dsimp [due,n,visit,age,date,refill,phase] at d ⊢
    omega
  rw [bitAt,read a.high f]
  by_cases b : visit p n<s
  · exact a.past n b (by rw [g];decide +kernel)
  by_cases v : n≤m+y
  · have x : n≠m+y := by
      intro e
      have u : send (phase n)=true := by rw [g];decide +kernel
      rw [e,flag a.stage.room.1,q] at u
      contradiction
    rw [a.stage.zero (by omega) v,decide_eq_true x]
  exact a.later q (by omega) (by dsimp [n,origin,delay,lastX];split <;> omega)

theorem ledger (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) :
    credits p (run z (date p m y i)) (edge p+↑(date p m y i))=true :=
  decide_eq_true (fun k => inBook a q e k.val)

theorem readDebit (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    debit p (run z (date p m y i)) cap=decide (i<y/13) := by
  rw [debit,trimmed a g,ledger a q e,Bool.true_and,get a q (by omega) g,decide_eq_decide]
  omega

variable {t : Nat}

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

theorem finiteRead (a : Pass p s m y prev z) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    let v := crop (run z (date p m y i)) cap
    debit p v cap=decide (i<y/13) ∧ amount p v cap=y/13-i := by
  exact ⟨(cropped a g).1.trans (readDebit a q e g),(cropped a g).2.trans (balance a q e g)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
