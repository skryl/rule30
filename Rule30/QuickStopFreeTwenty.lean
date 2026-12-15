import Rule30.QuickStopFreeTwentyRun

/-! A local Rule 30 obstruction, independent of the receiver.
When site 2 exhibits the indicated forty-eight samples, a period
eleven at site 20 cannot persist for these same samples. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {x : Row} {u i t : Nat}

def bad (a b c p q : Bool) :=
  (a && (true ^^ (p ^^ b))) ||
    ((true ^^ a) && (true ^^ b) && p && (true ^^ (q ^^ c)))

theorem legal (x : Row) (t : Nat) :
    bad (run x t 20) (run x (t+1) 20) (run x (t+2) 20)
      (run x t 19) (run x (t+1) 19)=false := by
  have h : ∀ a e f p q : Bool,
      let b := localRule p a e
      let c := localRule q b (localRule a e f)
      bad a b c p q=false := by decide +kernel
  exact h (run x t 20) (run x t 21) (run x t 22) (run x t 19) (run x (t+1) 19)

theorem survives (h : Cycles x) (m : Match x u i) (l : i<width) (v : Drive x)
    (g : t<46) : (reject u t).testBit i=false := by
  simp only [reject,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,all l,
    period h m (t:=t) (by omega),period h m (t:=t+1) (by omega),
    period h m (t:=t+2) (by omega),
    replay h m l v (t:=t) (j:=1) (by omega) (by decide),
    replay h m l v (t:=t+1) (j:=1) (by omega) (by decide)]
  exact legal x t

theorem obstruction (v : Drive x) : ¬Cycles x := by
  intro h
  obtain ⟨u,i,s,l,m⟩ := matching h
  have no (t : Nat) (g : t≤46) : (total u t).testBit i=false := by
    induction t with
    | zero => simp [total]
    | succ t ih =>
      rw [total,Nat.testBit_or,ih (by omega),survives h m l v (by omega)]
      decide
  have y := no 46 (Nat.le_refl _)
  rw [blocked _ s,all l] at y
  contradiction

theorem mismatch (v : Drive x) : ∃ t,t<37 ∧ run x t 20≠run x (t+11) 20 := by
  apply Classical.byContradiction
  intro e
  exact obstruction v (fun t l => Classical.byContradiction (fun h => e ⟨t,l,h⟩))

end Rule30.Quick.Stop.Free.Port.Lag20
