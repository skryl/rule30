import Rule30.CompassGrowthCounterRaceStoreRead

/-!
Every thirteenth-success slot has drain-grid index 1 mod 13.
A terminal in that color would have halted the machine, so at
a refill every such slot in the preceding history is high.
Check this condition independently of the recovered cursor. In
particular deleting an actual credit cannot be hidden by moving
the cursor to a different position in the damaged readback.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store

def due (p : Nat) (b : Int) (k : Nat) :=
  edge p+↑(visit p 0+1+age 0 k)≤b

instance (p : Nat) (b : Int) (k : Nat) : Decidable (due p b k) := by
  unfold due;infer_instance

def credits (p : Nat) (w : Row) (b : Int) : Bool :=
  decide (∀ k : Fin b.toNat, due p b k.val → bitAt w b (age 0 k.val)=true)

def debit (p : Nat) (w : Row) (cap : Int) : Bool :=
  credits p w (trim w cap) && token p w cap 0

variable {p s m y i j : Nat} {prev : Option (Fin 13)} {z : Row} {cap : Int}

theorem inBook (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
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
  have w := a.next h q
  by_cases b : visit p n<finish p (m+y)
  · exact w.past n b (by rw [g];decide +kernel)
  have v : n<restart m y+y/13 := by dsimp [n,restart,lastX];omega
  rw [w.stage.zero (by omega) (by omega),decide_eq_true (by omega)]

theorem ledger (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) :
    credits p (run z (date p m y i)) (edge p+↑(date p m y i))=true :=
  decide_eq_true (fun k => inBook a h q e k.val)

theorem readDebit (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    debit p (run z (date p m y i)) cap=decide (i<y/13) := by
  rw [debit,trimmed a g,ledger a h q e,Bool.true_and,get a h q (by omega) g,decide_eq_decide]
  omega

def route (p x i : Nat) (w : Row) (cap : Int) :=
  if debit p w cap then give p x i else drain p x 0

theorem direct (a : Pass p s m y prev z) (h : 0<y) (q : hit (phase y)=false)
    (e : i≤y/13) (g : edge p+↑(date p m y i)≤cap) :
    Two.step (program p) (back p (y/13) i)=route p (y/13) i (run z (date p m y i)) cap := by
  simp only [back_step _ _ _ e,route,readDebit a h q e g,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
