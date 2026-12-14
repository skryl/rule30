import Rule30.PacketSupplyFlow

/-!
All six observations in one record use single sites of the actual CA.
A single-site comparison after the write has the same observation
schedule at every subsequent stage.
-/
namespace Rule30.Diagonal.Packets.Supply

structure Record (r : Row) (t : Nat) (j : Int) (x : Bool) (op : Bool × Bool) (z : Bool) : Prop where
  input : run r t j = x
  control : run r (t+70) (j-71) = !op.1
  old : run r (t+228) (j-228) = op.2
  pending : run r (t+311) (j-145) = op.2
  written : run r (t+312) (j-144) = z
  linked : run r (t+330) (j-152) = z

variable {v : Scans} {r : Row} {n i s m : Nat} {p : Program} {x b d : Bool}

private theorem relabel {t u : Nat} {i j : Int} {x : Bool}
    (h : run r t i = x) (e : t=u) (f : i=j) : run r u j = x := by
  subst u j;exact h

theorem Future.observe (h : Future v s n p i x) {t : Nat} {j : Int}
    (raw : ∀ a b : Nat, v (s+a) (n+b) =
      (run r (t+a+b) (j+a-b-1),run r (t+a+b) (j+a-b))) (k : Nat) :
    Record r (t+330*k) (j-152*k) (resume p i x k) (p (i+k)) (resume p i x (k+1)) := by
  have e := h.trace k
  dsimp only at e
  have a := congrArg Prod.snd e.1
  have b := e.2.1
  have c := e.2.2.1
  have d := congrArg Prod.snd e.2.2.2.1
  have f := e.2.2.2.2
  have g := congrArg Prod.snd (h.reaches (k+1)).here
  simp only [Nat.add_assoc,raw] at a b c d f g
  exact ⟨relabel a (by omega) (by omega),relabel b (by omega) (by omega),
    relabel c (by omega) (by omega),relabel d (by omega) (by omega),
    relabel f (by omega) (by omega),relabel g (by omega) (by omega)⟩

theorem records (p : Program) (x : Bool) (k : Nat) :
    Record (row p x) (330*k) (-2-152*k) (eval p x k) (p k) (eval p x (k+1)) := by
  have h : Future (pairAt (seed p x)) 0 2 p 0 (eval p x 0) :=
    ⟨orbit p x 0,Sweep.orbit (blank _ _) _⟩
  have a := h.observe (r:=row p x) (t:=0) (j:=-2) (by
    intro u w
    rw [Sweep.physical,row,← run_add]
    congr 2 <;> omega) k
  simpa only [resume_eval,Nat.zero_add] using a

def change (p : Program) (x : Bool) (k : Nat) (z : Bool) :=
  Forward.put (run (row p x) (330*k+312)) (-2-152*k-144) z

theorem changed (p : Program) (x : Bool) (k : Nat) (z : Bool) (l : Nat) :
    Record (change p x k z) (18+330*l) (-2-152*(↑k+1)-152*l)
      (resume p (k+1) z l) (p (k+1+l)) (resume p (k+1) z (l+1)) := by
  have e := replace (blank p x) (operations p x k) z
  dsimp only at e
  apply e.2.observe
  intro a b
  rw [Sweep.later _ _ _ _ _ _ (by omega),e.1,
      show 89*k+84+(2+241*k+228)=2+(330*k+312) by omega,
      show (↑(89*k+84:Nat):Int)-↑(2+241*k+228:Nat) = -2-152*k-144 by omega,
      run_add,← row,← change]
  rw [show 89*k+89+a+(2+241*k+241+b)-(2+(330*k+312)) = 18+a+b by omega,
      show (↑(89*k+89+a+(2+241*k+241+b):Nat):Int)-2*↑(2+241*k+241+b:Nat) =
        -2-152*(↑k+1)+a-b by omega]

theorem reversed (p : Program) (x : Bool) (k : Nat) (e : ∀ j, k<j → (p j).1=true)
    (l : Nat) :
    Record (change p x k (!(eval p x (k+1)))) (18+330*l) (-2-152*(↑k+1)-152*l)
      (!(eval p x (k+1+l))) (p (k+1+l)) (!(eval p x (k+1+l+1))) := by
  have h := changed p x k (!(eval p x (k+1))) l
  rw [complement e,complement e,resume_eval,resume_eval,← Nat.add_assoc] at h
  exact h

end Rule30.Diagonal.Packets.Supply
