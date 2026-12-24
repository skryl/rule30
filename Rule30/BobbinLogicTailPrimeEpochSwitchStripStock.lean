import Rule30.BobbinLogicTailPrimeEpochSwitchStripCount
import Rule30.BobbinLogicTailPrimeEpochSwitchStripLive

/-! Physical locations, the test at zero and simultaneous reversible
storage for the unbounded countdown. The family of loaded orbits
and this family of counts have the same rule, head and exteriors. -/
namespace Rule30.WriteChain.Strip

theorem zerosLength (n : Nat) (w : Word) : (zeros n w).length=n+w.length := by
  induction n with
  | zero => simp [zeros]
  | succ n ih => rw [zeros,List.length_cons,ih];omega

theorem stockLength (n : Nat) (b : Bool) (v : Word) :
    (stock n b v).length=4*n+6+v.length := by
  rw [stock,zerosLength]
  simp only [tag,List.length_cons]
  omega

theorem bodyLength (k : Nat) (b : Bool) (v : Word) :
    (body b v k).length=v.length+4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [body,grow,rawSize,List.length_cons,rawSize,List.length_cons,ih]
    omega

theorem countPlace (n : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤n) :
    place (stock n b v) (2*k)=k := by
  have c := width (stock n b v) (2*k)
  rw [countdown n b v l,stockLength,stockLength,bodyLength] at c
  omega

theorem countPayload (n : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤n) :
    let w := stock (n-k) b (body b v k)
    Paint (run (seed (stock n b v)) (2*k)) k w ∧
    rewind w (2*k)=stock n b v := by
  have c := running (stock n b v) (2*k)
  have q := roundTrip (active n b v).1 (2*k)
  rw [countPlace n b v l,countdown n b v l] at c
  rw [countdown n b v l] at q
  exact ⟨c,q⟩

theorem countSite (n : Nat) (b : Bool) (v : Word) {k : Nat} (l : k≤n) :
    let x := run (seed (stock n b v)) (2*k)
    (x (2*↑k+3)=true ↔ k=n) ∧
    (k=n → x (2*↑k+6)=b) := by
  have c := (countPayload n b v l).1
  dsimp only
  rw [show (2:Int)*↑k+3=2*↑k+1+↑(2:Nat) by omega,show (2:Int)*↑k+6=2*↑k+1+↑(5:Nat) by omega,
    c.2,c.2]
  by_cases p : k=n
  · rw [show n-k=0 by omega]
    exact ⟨⟨fun _ => p,fun _ => rfl⟩,fun _ => rfl⟩
  rw [show n-k=n-k-1+1 by omega,(positive (n-k-1) b _).2.1]
  simp [p]

theorem countAtZero (n : Nat) (b : Bool) (v : Word) :
    let w := evolve (stock n b v) (2*n)
    Delay w (if b then 8 else 4) ∧
    (body b v n).length=v.length+4*n ∧
    ∃i,i≤9 ∧ Pair (evolve w i) true false := by
  obtain ⟨_,t,d⟩ := zeroTest n b v (Nat.le_refl n)
  rw [if_pos rfl] at d
  have u : Retry (evolve (stock n b v) (2*n)) :=
    ⟨(zeroTest n b v (Nat.le_refl n)).1,t.mpr rfl⟩
  exact ⟨d,bodyLength _ _ _,u.soon⟩

end Rule30.WriteChain.Strip
