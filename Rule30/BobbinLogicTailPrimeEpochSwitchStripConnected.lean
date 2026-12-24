import Rule30.BobbinLogicTailPrimeEpochSwitchStripLaunch

/-! A single finite initialization gives an arbitrary long destructive
count, a late branch controlled by a single pin, a reversible body
and indefinite growth with recurrent 10 operations. -/
namespace Rule30.WriteChain.Strip.Launch

theorem stamped (m : Nat) (b : Bool) (v : Word) : Root (input m b v) := by
  have h (n : Nat) : Final false (copies block0 n (east0 b v)) := by
    induction n with
    | zero => exact ended v
    | succ n ih => exact ih
  refine ⟨rfl,h (2*m),⟨alternating,by decide,?_,Or.inr ?_⟩,Or.inr ?_⟩
  · intro i l
    exact (started _).1 i (by omega)
  · rw [firstTen]
    simp [packed,atBit,input,west0]
  rw [input]
  cases 2*m <;> simp [seed,step,atBit,west0,copies,block0,east0,localRule]

private theorem size (n : Nat) (w : Word) : (copies block0 n w).length=6*n+w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,block0,List.length_cons,ih]
    omega

theorem fixed (m : Nat) (b : Bool) (v : Word) : place (input m b v) 4=5 := by
  have l : (input m b v).length=25+12*m+v.length := by
    simp only [input,west0,List.length_cons,size,east0,List.length_append,List.length_nil]
    omega
  have g : (receiver b v).length=9+v.length := by
    simp only [receiver,List.length_drop,east4,east3,east2,east1,east0,
      rawSize,List.length_cons,List.length_append,List.length_nil]
    omega
  have h := width (input m b v) 4
  rw [runFour,stockLength,l,g] at h
  omega

theorem arrived (m : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤3*m+1) :
    let x := input m b v
    let y := stock (3*m+1-k) b (body b (receiver b v) k)
    evolve x (4+2*k)=y ∧ place x (4+2*k)=5+k ∧ rewind y (4+2*k)=x := by
  dsimp only
  have g := width (input m b v) (4+2*k)
  have p := width (input m b v) 4
  have q := width (stock (3*m+1) b (receiver b v)) (2*k)
  rw [add,runFour] at g
  rw [runFour,fixed] at p
  rw [countPlace _ _ _ l] at q
  have e : evolve (input m b v) (4+2*k)=stock (3*m+1-k) b (body b (receiver b v) k) := by
    rw [add,runFour,countdown _ _ _ l]
  exact ⟨e,by omega,by rw [←e,roundTrip (stamped _ _ _).1]⟩

theorem signal (m : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤3*m+1) :
    let x := run (seed (input m b v)) (4+2*k)
    (x (2*↑k+13)=true ↔ k=3*m+1) ∧ (k=3*m+1 → x (2*↑k+16)=b) := by
  have p := running (input m b v) (4+2*k)
  obtain ⟨e,h,_⟩ := arrived m b v l
  rw [e,h] at p
  dsimp only
  rw [show (2:Int)*↑k+13=2*↑(5+k:Nat)+1+↑(2:Nat) by omega,
    show (2:Int)*↑k+16=2*↑(5+k:Nat)+1+↑(5:Nat) by omega,p.2,p.2]
  by_cases a : k=3*m+1
  · rw [show 3*m+1-k=0 by omega]
    exact ⟨⟨fun _ => a,fun _ => rfl⟩,fun _ => rfl⟩
  rw [show 3*m+1-k=3*m+1-k-1+1 by omega,(positive (3*m+1-k-1) b _).2.1]
  simp [a]

theorem connected (m : Nat) (b : Bool) (v : Word) :
    let n := 3*m+1
    let x := input m b v
    let w := evolve x (4+2*n)
    Pair w true true ∧ Next w=b ∧ Delay w (if b then 8 else 4) ∧
    (∃i,i≤9 ∧ Pair (evolve w i) true false) ∧
    (∀k,Live x k) := by
  have h := stamped m b v
  obtain ⟨d,_,p⟩ := countAtZero (3*m+1) b (receiver b v)
  dsimp only
  rw [add,runFour]
  refine ⟨?_,?_,d,p,h.live⟩
  · rw [countdown _ _ _ (Nat.le_refl _),Nat.sub_self]
    exact (empty _ _).1
  rw [countdown _ _ _ (Nat.le_refl _),Nat.sub_self]
  exact (empty _ _).2

theorem continuation (m : Nat) (b : Bool) (v : Word) :
    let n := 3*m+1
    let x := input m b v
    let y := evolve x (4+2*n+4)
    if b then Pair y true false else High y := by
  obtain ⟨h,p,_⟩ := connected m b v
  have q := h.continuation
  rw [p] at q
  dsimp only
  rw [add]
  exact q

end Rule30.WriteChain.Strip.Launch
