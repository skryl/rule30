import Rule30.CompassChimeTwin

/-!
From either input, both measured clocks agree through the launch
of the distinguishing command. Its choice differs. Their first
joint gates have opposite raw outputs at exactly the same time.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime.Panel
open Turn (top)
open Ruler (frame)

variable (q : Panel)

theorem opposite {n j : Nat} (h : j=Gray.index n) :
    Rightmost (q.row (n+gap j)) (q.row n) (q.tag j) := by
  obtain ⟨v,_⟩ := parallel h (Nat.le_refl _)
  obtain ⟨a,b⟩ := residue h
  obtain ⟨c,d⟩ := residue v
  have e : phase n=n+1+2^(j+3)*(2*a) := by rw [b,Nat.pow_succ,Nat.mul_assoc]
  have f : phase (n+gap j)=n+1+2^(j+3)*(3+2*c) := by
    rw [d,gap,Nat.pow_succ 2 (j+3),Nat.mul_assoc,Nat.mul_add];omega
  rw [row,row,e,f,Turn.Panel.tag]
  constructor
  · rw [q.stride,q.stride]
    simp [show (3+2*c)%2=1 by omega,show 2*a%2≠1 by omega]
  intro i hi
  rw [q.periodic _ _ _ i hi,q.periodic _ _ _ i hi]

theorem paired (j : Nat) :
    let x := q.row (top j)
    let y := q.row (twin j)
    let r := q.tag j
    q.ticks (twin j)=q.ticks (top j) ∧ q.latch x j=true ∧ q.latch y j=true ∧
      frame x (q.start j false) r=false ∧ frame y (q.start j false) r=true ∧
      frame x (q.finish j false) r=true ∧ frame y (q.finish j false) r=false := by
  have e := q.opposite (Turn.crest j).1
  have p := parallel (Turn.crest j).1 (Nat.le_refl _)
  obtain ⟨a,b,c,_⟩ := q.driven j
  have l : q.latch (q.row (twin j)) j=q.latch (q.row (top j)) j :=
    common e (q.decreasing (show j+1<j+3 by omega)) _
  dsimp only
  rw [l,twin,ticks,ticks,p.2.2.2,Bool.eq_not_of_ne (Ruler.front e (q.start j false)).1,
    Bool.eq_not_of_ne (Ruler.front e (q.finish j false)).1,a,b,c]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sameDates {j m : Nat} (h : label (Turn.step (top j)) m≤top (j+2)) :
    let a := Turn.step (top j)
    let b := Turn.step (twin j)
    label b m=label a m+gap j ∧ q.elapsed b m=q.elapsed a m := by
  let a := Turn.step (top j)
  let b := Turn.step (twin j)
  induction m with
  | zero =>
    have e : b=a+gap j := (parallel (Turn.crest j).1 (Nat.le_refl _)).2.2.1
    exact ⟨e,by simp [elapsed,zero]⟩
  | succ m ih =>
    have lt : label a m<top (j+2) :=
      Nat.lt_of_lt_of_le (higher a (Nat.lt_succ_self _)) h
    obtain ⟨e,t⟩ := ih (Nat.le_of_lt lt)
    rw [(crestPath j).2.1] at lt
    have v := shallow (crestPath j).1
      (Nat.le_trans (Nat.le_add_right _ _) (Turn.increase a m)) lt
    have r := parallel (rfl : Gray.index (label a m)=_) (Nat.le_of_lt v)
    dsimp only at *
    rw [succ,succ,e,r.2.2.1,q.plus,q.plus,t,e,ticks,ticks,r.2.2.2]
    exact ⟨rfl,rfl⟩

theorem synchronous {j m : Nat} (h : label (Turn.step (top j)) m=top (j+2)) :
    let t := m+1
    let k := j+2
    let a := q.row (top j)
    let b := q.row (twin j)
    let s := q.elapsed (top j) t
    (∀ i≤t, ∀ d, q.returns a i d ↔ q.returns b i d) ∧
      frame a s=q.row (top k) ∧ frame b s=q.row (top k+gap j) ∧
      (∀ d, q.returns a (t+1) d ↔ d=s+q.P*slow k) ∧
      (∀ d, q.returns b (t+1) d ↔ d=s+q.P*fast k) := by
  let a := top j
  let b := twin j
  have first : q.ticks b=q.ticks a := (q.paired j).1
  have clock (i : Nat) (hi : i≤m) : q.elapsed b (i+1)=q.elapsed a (i+1) := by
    have u : label (Turn.step a) i≤top (j+2) := by
      by_cases g : i=m
      · rw [g];exact Nat.le_of_eq h
      exact Nat.le_of_lt (Nat.lt_of_lt_of_eq (higher _ (by omega : i<m)) h)
    have c := (q.sameDates u).2
    have prepend (n d : Nat) : q.elapsed n (d+1)=q.ticks n+q.elapsed (Turn.step n) d := by
      have t := (q.reaches (Turn.step n) d).2.1
      have p : label n (d+1)=label (Turn.step n) d := rfl
      rw [elapsed,p,ticks,elapsed,←Nat.mul_add]
      rw [advance] at t ⊢
      congr 1
      omega
    rw [prepend,prepend,first,c]
  have p : label a (m+1)=top (j+2) := h
  have r : label b (m+1)=top (j+2)+gap j := (q.sameDates (Nat.le_of_eq h)).1.trans (by rw [h])
  have x : frame (q.row a) (q.elapsed a (m+1))=q.row (top (j+2)) := by rw [(q.reaches _ _).2.2,p]
  have y : frame (q.row b) (q.elapsed a (m+1))=q.row (top (j+2)+gap j) := by
    rw [←clock m (Nat.le_refl _),(q.reaches _ _).2.2,r]
  have v := Ruler.front (q.opposite (Turn.crest j).1) (q.elapsed a (m+1))
  change Rightmost (frame (q.row b) _) (frame (q.row a) _) _ at v
  rw [x,y] at v
  obtain ⟨_,_,_,_,_,u,w⟩ := q.forced (k:=j+2) v
  have commonDates (i : Nat) (hi : i≤m+1) (d : Nat) :
      q.returns (q.row a) i d ↔ q.returns (q.row b) i d := by
    cases i with
    | zero => simp [returns]
    | succ i => rw [q.exactReturns,q.exactReturns,clock i (by omega)]
  refine ⟨commonDates,x,y,q.extend (q.exactReturns a _) ?_,q.extend ?_ ?_⟩
  · intro t;rw [x,u]
  · intro t;rw [←commonDates _ (Nat.le_refl _),q.exactReturns]
  intro t;rw [y,w]

end Rule30.Rotor.Front.Pair.Compass.Chime.Panel
