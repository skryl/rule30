import Rule30.GridRevisitMajorityHigherTripleFront

/-!
At a fixed clock tick, the moving trigger changes whether a generated
result at a distant stationary site survives to that same site's next
write. The diagnostic makes no assumption that the incoming operands
or the old result agree between the two runs.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false

def keep (x : Row) (i : Int) := step x i ^^ step (put x i (!x i)) i
def feed (x : Row) (i : Int) := x (i-1) ^^ x (i+1)
def repair (x : Row) (t : Nat) (p : Int) (b : Bool) := put (run x t) p b

theorem keep_eq (x : Row) (i : Int) : keep x i=(!x (i+1)) := by
  simp (disch := omega) only [keep,step,put,localRule,if_neg,ite_true]
  exact (by decide : ∀a b c : Bool,((a ^^ (b || c)) ^^ (a ^^ ((!b) || c)))=(!c)) _ _ _

theorem action (x : Row) (i : Int) :
    step x i=(feed x i ^^ (keep x i && x i)) := by
  rw [keep_eq,step,localRule,feed]
  exact (by decide : ∀a b c : Bool,(a ^^ (b || c))=(a ^^ c ^^ (!c && b))) _ _ _

theorem trial (x : Row) (i : Int) (a : Bool) :
    step (put x i a) i=(feed x i ^^ (keep x i && a)) := by
  rw [action,feed,feed,keep_eq,keep_eq]
  simp (disch := omega) only [put,if_neg,ite_true]

variable {x : Row} {p : Int} {t u : Nat} {b : Bool}

/-- The two bits are *generated* by the usual run. Four samples in
the finite difference are on the original run, a signal repair,
a test of the old register, and both interventions, respectively. -/
theorem Arrival.switch (g : Arrival x t p b u) (n : Nat) :
    let y := run x (u+n+1)
    let z := run (repair x t p b) (u-t+n+1)
    let i := (↑n:Int)
    keep y i=(!keep z i) ∧
      run x (u+n+2) i=(feed y i ^^ (keep y i && y i)) ∧
      (step y i ^^ step (put y i (!y i)) i ^^
        step z i ^^ step (put z i (!z i)) i)=true := by
  have h := (g.reached (n+1)).1
  rw [←Nat.add_assoc,←Nat.add_assoc,Int.natCast_succ] at h
  have s : keep (run x (u+n+1)) ↑n=(!keep (run (repair x t p b) (u-t+n+1)) ↑n) := by
    rw [keep_eq,keep_eq]
    exact (by decide : ∀a c : Bool,a≠c → (!a)=(!(!c))) _ _ h
  refine ⟨s,action _ _,?_⟩
  dsimp only
  rw [Bool.xor_assoc _ (step _ _) (step _ _)]
  change (keep _ _ ^^ keep _ _)=true
  rw [s]
  simp

theorem Arrival.fixed (g : Arrival x t p b u) :
    let y := run x (u+1)
    let z := run (repair x t p b) (u-t+1)
    (step (put y 0 (!y 0)) 0≠run x (u+2) 0 ↔
     step (put z 0 (!z 0)) 0=run (repair x t p b) (u-t+2) 0) := by
  have a := (g.switch 0).1
  dsimp only
  exact (by decide : ∀a c d f : Bool,(a ^^ c)=(!(d ^^ f)) → (c≠a ↔ f=d)) _ _ _ _ a

end Rule30.Grid.Revisit.Majority.Higher.Triple
