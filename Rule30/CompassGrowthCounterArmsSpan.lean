import Rule30.CompassGrowthCounterArmsEffect

/-!
One changed site can select arbitrarily different intermediate
register amounts. In this family the low word tests X n+1 times,
then Y n+1 times. The high word uses the opposite ordering.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Span

def width (n : Nat) := 2*n+1

def program (n : Nat) : Program (width n) := fun b q =>
  if b=decide (q.val<n+1) then ⟨.decY,false,true⟩ else ⟨.decX,false,true⟩

variable (n : Nat) (b : Bool)

theorem index {i : Nat} (a : i<width n+1) : (slot (width n) i).val=i :=
  Nat.mod_eq_of_lt a

def offsets (i : Nat) : Pairing :=
  let f : Offset := ⟨min i (n+1),0⟩
  let g : Offset := ⟨i-(n+1),0⟩
  if b then ⟨g,f⟩ else ⟨f,g⟩

theorem profiles {i : Nat} (a : i≤width n+1) :
    profile (ops (program n) b) i=offsets n b i := by
  induction i with
  | zero => cases b <;> simp [profile,offsets,Pairing.beginAt]
  | succ i ih =>
    rw [profile,ih (by omega),ops,program,index n a]
    cases b <;> by_cases h : i<n+1 <;>
      simp [offsets,h,Pairing.proceed,Offset.dec] <;> omega

theorem valid : Valid (program n) := by
  constructor
  · have a : (slot (width n) 0).val=0 := index n (by omega)
    simp [ops,program,a]
  · intro q;rw [ops,program];split <;> decide
  rw [profiles n _ (Nat.le_refl _),profiles n _ (Nat.le_refl _)]
  simp [offsets,width];omega

theorem before (m : Money) (h : n+1≤m.x) {i : Nat} (a : i≤n+1) :
    state (program n) m b i=candidate (program n) m i b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : release (program n) m i b≠true := by
      intro f
      have g := (((valid n).released m i b).mp f).2.2
      have u : used (program n) i≤i := (debit (ops (program n) false) i).1
      omega
    have q := index n (i:=i) (by unfold width;omega)
    have z : (slot (width n) i).val≠width n := by unfold width at *;omega
    rw [state,path_step (Nat.zero_le _)]
    unfold state at ih
    rw [ih (by omega),(valid n).progress,if_neg e,route,pick,if_neg z]

theorem midpoint (x y : Nat) :
    let m := Money.mk (x+(n+1)) (y+(n+1))
    let z := code.row (input (program n) m b)
    let s := state (program n) m b (n+1)
    run z (n+1) (site (count (width n) m) (n+1))=b ∧
      (s.x,s.y)=if b then (x+(n+1),y) else (x,y+(n+1)) := by
  let m := Money.mk (x+(n+1)) (y+(n+1))
  have a := before n b m (Nat.le_add_left _ _) (Nat.le_refl _)
  have l : n+1≤width n+1 := by unfold width;omega
  have g : n+1≤count (width n) m := by
    unfold count limit
    rw [Nat.succ_mul]
    omega
  have r := ((launch (program n) m b (valid n)).observed (Nat.zero_le _) g).2
  change _=label (state (program n) m b (n+1)) at r
  rw [a] at r
  dsimp only
  rw [prepared]
  exact ⟨r,by
    change ((state (program n) m b (n+1)).x,(state (program n) m b (n+1)).y)=_
    rw [a,candidate,memory,profiles n b l]
    cases b <;> simp [offsets,Pairing.get,Offset.get,m]⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Span
