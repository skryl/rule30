import Rule30.LampStopBorrowToggleContactOctetFieldTouch

/-!
A one-site causal test for an update of any digit at any depth.
If the digit changes on the next controller beat, there was a last
instant with the second eastern neighbor low. Flipping the closer
neighbor there cancels the update on the next beat. The test changes
only that one cell and preserves all rays farther east forever.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7700

def Test (x : Row) (q : Int) (n : Nat) :=
  ∃s,s<n ∧
    let y := frame x s
    let z := change y (q+1) true
    y (q+2)=false ∧
    (∀t,s<t → t<n → frame x t (q+2)=true) ∧
    z (q+1)= !y (q+1) ∧ (∀r,r≠q+1 → z r=y r) ∧
    (∀t,Rightmost (frame z t) (frame y t) (q+1)) ∧
    frame z 1 q= !frame y 1 q ∧
    frame z (n-s) q= !frame x n q

private theorem last (f : Nat → Bool) (n : Nat) (h : ∃s,s<n ∧ f s=false) :
    ∃s,s<n ∧ f s=false ∧ ∀t,s<t → t<n → f t=true := by
  induction n with
  | zero => obtain ⟨s,l,_⟩ := h;omega
  | succ n ih =>
    cases w : f n with
    | false => exact ⟨n,by omega,w,fun _ a b=>by omega⟩
    | true =>
      obtain ⟨t,l,e⟩ := h
      have b : t≠n := by intro g;rw [g,w] at e;contradiction
      obtain ⟨s,u,z,v⟩ := ih ⟨t,by omega,e⟩
      refine ⟨s,by omega,z,?_⟩
      intro r a g
      by_cases k : r=n
      · rw [k,w]
      exact v _ a (by omega)

private theorem repeated (x : Row) (q : Int) (m : Nat)
    (g : ∀s,s<2*m → frame x s (q+2)=true) : frame x (2*m) q=x q := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=2*m+1+1 by omega,HiddenTile.advance,
      g _ (by omega),localRule,Bool.or_true,Bool.xor_true,HiddenTile.advance,
      g _ (by omega),localRule,Bool.or_true,Bool.xor_true,Bool.not_not,
      ih (fun s l=>g s (by omega))]

private theorem initialTest (x : Row) (q : Int) (n s : Nat) (l : s<n)
    (a : frame x s (q+2)=false)
    (w : ∀t,s<t → t<n → frame x t (q+2)=true) :
    Test x q n := by
  let y := frame x s
  let z := change y (q+1) true
  have raw : z (q+1)= !y (q+1) := by simp [z,change,HiddenTile.Relay.put]
  have other (r) (h : r≠q+1) : z r=y r := by simp [z,change,HiddenTile.Relay.put,h]
  have e : Rightmost z y (q+1) :=
    ⟨by rw [raw];cases y (q+1) <;> decide,fun _ l=>other _ (by omega)⟩
  have first : frame z 1 q= !frame y 1 q := by
    change y (q+2)=false at a
    rw [HiddenTile.advance,HiddenTile.advance,Ruler.origin,Ruler.origin,
      other q (by omega),other (q+2) (by omega),raw,a,localRule,localRule,
      Bool.or_false,Bool.or_false]
    exact (by decide : ∀a b : Bool,(a ^^ !b)= !(a ^^ b)) _ _
  have flipped (k : Nat) (u : s+(k+1)≤n) :
      frame z (k+1) q= !frame y (k+1) q := by
    induction k with
    | zero => exact first
    | succ k ih =>
      have b : frame y (k+1) (q+2)=true := by
        rw [show y=frame x s by rfl,←Ruler.add]
        exact w _ (by omega) (by omega)
      rw [HiddenTile.advance,HiddenTile.advance y (k+1) q,
        (Ruler.front e (k+1)).2 (q+2) (by omega),b,localRule,localRule,
        Bool.or_true,Bool.or_true,ih (by omega)]
      simp
  refine ⟨s,l,a,w,raw,other,Ruler.front e,first,?_⟩
  change frame z (n-s) q= !frame x n q
  have g := flipped (n-s-1) (by omega)
  rw [show n-s-1+1=n-s by omega,show y=frame x s by rfl,←Ruler.add,
    show s+(n-s)=n by omega] at g
  exact g

theorem required (x : Row) (q : Int) (m : Nat)
    (h : frame x (2*m) q≠x q) : Test x q (2*m) := by
  have e : ∃s,s<2*m ∧ frame x s (q+2)=false := by
    apply Classical.byContradiction
    intro no
    apply h
    apply repeated
    intro s l
    cases g : frame x s (q+2)
    · exact False.elim (no ⟨s,l,g⟩)
    rfl
  obtain ⟨s,l,a,b⟩ := last (fun t=>frame x t (q+2)) _ e
  exact initialTest x q _ _ l a b

theorem cancel (d : Bool) (i k : Nat) (h : bank d (k+1) i≠bank d k i) :
    Test (visitAt d k) (tap d i) 12288 := by
  rw [bank,bank,visitAt,visitAt,Nat.mul_succ,Ruler.add] at h
  exact required _ _ 6144 h

theorem repeatedEdit (d : Bool) (i k : Nat) :
    ∃m,k≤m ∧ m<k+2^i ∧ bank d (m+1) i≠bank d m i ∧
      Test (visitAt d m) (tap d i) 12288 := by
  have e : ∃m,k≤m ∧ m<k+2^i ∧ bank d (m+1) i≠bank d m i := by
    apply Classical.byContradiction
    intro no
    have same (s : Nat) (l : s≤2^i) : bank d (k+s) i=bank d k i := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [←Nat.add_assoc,←ih (by omega)]
        exact Classical.byContradiction (fun g=>no ⟨k+s,by omega,by omega,g⟩)
    have b := same _ (Nat.le_refl _)
    rw [digital d i k] at b
    cases g : bank d k i <;> simp [g] at b
  obtain ⟨m,l,p,v⟩ := e
  exact ⟨m,l,p,v,cancel _ _ _ v⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
