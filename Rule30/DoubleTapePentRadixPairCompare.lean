import Rule30.DoubleTapePentRadixPairDate

/-! A simultaneous comparison without precomputing which input
wins. Each source bit appears twice in its own lane. The only
padding symbol is zero. A complete block returns both the live
and quiet packets to their starting states. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Compare
open Date (DataBits finite firstAlarm)
open Queue (tape)

def laneX (x : DataBits) (n : Nat) := if n%4<2 then x (n/4) else false
def laneY (y : DataBits) (n : Nat) := if n%2=0 then y (n/4) else false
def inputs (x y : DataBits) : Stream := fun n => (laneX x n,laneY y n)
def mismatch (x y : DataBits) (k : Nat) := x k=true ∧ y k=false
def alarm (x y : DataBits) (t : Nat) := ∃k,t=anchor (4*k+1) ∧ mismatch x y k

theorem values (x y : DataBits) (k : Nat) :
    inputs x y (4*k)=(x k,y k) ∧ inputs x y (4*k+1)=(x k,false) ∧
    inputs x y (4*k+2)=(false,y k) ∧ inputs x y (4*k+3)=(false,false) := by
  simp only [inputs,laneX,laneY]
  rw [if_pos (show 4*k%4<2 by omega),if_pos (show 4*k%2=0 by omega),
    if_pos (show (4*k+1)%4<2 by omega),if_neg (show (4*k+1)%2≠0 by omega),
    if_neg (show ¬(4*k+2)%4<2 by omega),if_pos (show (4*k+2)%2=0 by omega),
    if_neg (show ¬(4*k+3)%4<2 by omega),if_neg (show (4*k+3)%2≠0 by omega),
    show 4*k/4=k by omega,show (4*k+1)/4=k by omega,show (4*k+2)/4=k by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

private def a (x y : Bool) (i : Value) := advance (x,y) i
private def b (x y : Bool) (i : Value) := advance (x,false) (a x y i)
private def c (x y : Bool) (i : Value) := advance (false,y) (b x y i)

private theorem calcBlock (x y : DataBits) (k : Nat) (i : Value) :
    let f := value (inputs x y) 0 i
    f (4*k+1)=a (x k) (y k) (f (4*k)) ∧
    f (4*k+2)=b (x k) (y k) (f (4*k)) ∧
    f (4*k+3)=c (x k) (y k) (f (4*k)) ∧
    f (4*k+4)=advance (false,false) (c (x k) (y k) (f (4*k))) := by
  dsimp only
  obtain ⟨r,s,t,u⟩ := values x y k
  have h (j : Nat) : value (inputs x y) 0 i (j+1)=
      advance (inputs x y j) (value (inputs x y) 0 i j) := by rw [value_succ,Nat.zero_add]
  rw [h (4*k+3),h (4*k+2),h (4*k+1),h (4*k),r,s,t,u]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem reset (x y : DataBits) (i : Value) (h : i=6 ∨ i=3) (k : Nat) :
    value (inputs x y) 0 i (4*k)=i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,(calcBlock x y k i).2.2.2,ih]
    exact (by decide : ∀r s : Bool,∀j : Value,j=6 ∨ j=3 →
      advance (false,false) (c r s j)=j) _ _ _ h

theorem hit (x y : DataBits) (j : Nat) :
    value (inputs x y) 0 6 j=4 ↔ ∃k,j=4*k+1 ∧ mismatch x y k := by
  let k := j/4
  have h := calcBlock x y k 6
  dsimp only at h
  have w := reset x y 6 (.inl rfl) k
  rw [w] at h
  obtain ⟨r,s,t,_⟩ := h
  have e : ∀m,j=4*m+1 → m=k := by unfold k;omega
  have g : (∃m,j=4*m+1 ∧ mismatch x y m) ↔ j=4*k+1 ∧ mismatch x y k := by
    constructor
    · rintro ⟨m,u,l⟩
      rw [←e m u]
      exact ⟨u,l⟩
    exact fun p => ⟨k,p⟩
  rw [g]
  rcases (show j=4*k ∨ j=4*k+1 ∨ j=4*k+2 ∨ j=4*k+3 by unfold k;omega) with v|v|v|v
  · rw [v,w]
    exact iff_of_false (by decide) (fun p => by omega)
  · rw [v,r,and_iff_right rfl,mismatch]
    exact (by decide : ∀p q : Bool,a p q 6=4 ↔ p=true ∧ q=false) _ _
  · rw [v,s]
    exact iff_of_false ((by decide : ∀p q : Bool,b p q 6≠4) _ _) (fun p => by omega)
  rw [v,t]
  exact iff_of_false ((by decide : ∀p q : Bool,c p q 6≠4) _ _) (fun p => by omega)

theorem silent (x y : DataBits) (j : Nat) : value (inputs x y) 0 3 j≠4 := by
  let k := j/4
  have h := calcBlock x y k 3
  dsimp only at h
  have w := reset x y 3 (.inr rfl) k
  rw [w] at h
  obtain ⟨r,s,t,_⟩ := h
  rcases (show j=4*k ∨ j=4*k+1 ∨ j=4*k+2 ∨ j=4*k+3 by unfold k;omega) with v|v|v|v
  · rw [v,w];decide
  · rw [v,r];exact (by decide : ∀p q : Bool,a p q 3≠4) _ _
  · rw [v,s];exact (by decide : ∀p q : Bool,b p q 3≠4) _ _
  rw [v,t];exact (by decide : ∀p q : Bool,c p q 3≠4) _ _

variable {x y : DataBits} {z : Row}

theorem report (g : Ready z (inputs x y) 0 6) (t : Nat) :
    (found z t ↔ alarm x y t) ∧ (detector.fires (run z t) ↔ alarm x y t) := by
  have e : (∃r,t=anchor r ∧ value (inputs x y) 0 6 r=4) ↔ alarm x y t := by
    constructor
    · rintro ⟨r,u,h⟩
      obtain ⟨k,rfl,w⟩ := (hit _ _ _).mp h
      exact ⟨k,u,w⟩
    rintro ⟨k,u,h⟩
    exact ⟨_,u,(hit _ _ _).mpr ⟨k,rfl,h⟩⟩
  exact ⟨(g.report t).1.trans e,(g.report t).2.trans e⟩

theorem control (g : Ready z (inputs x y) 0 3) : Date.quiet z := by
  intro t
  rw [(g.report _).1,(g.report _).2]
  exact ⟨fun ⟨k,_,h⟩ => silent x y k h,fun ⟨k,_,h⟩ => silent x y k h⟩

theorem equal (g : Ready z (inputs x x) 0 6) : Date.quiet z := by
  intro t
  rw [(report g t).1,(report g t).2]
  have h : ¬alarm x x t := by rintro ⟨_,_,a,b⟩;rw [a] at b;contradiction
  exact ⟨h,h⟩

theorem first (g : Ready z (inputs x y) 0 6) (k : Nat) :
    firstAlarm z (anchor (4*k+1)) ↔ mismatch x y k ∧ ∀j,j<k → ¬mismatch x y j := by
  constructor
  · intro h
    obtain ⟨r,e,q⟩ := (report g _).1.mp h.1
    have l : r=k := by unfold anchor period at e;omega
    subst r
    exact ⟨q,fun j u w => (h.2.2 _ (by unfold anchor period;omega)).1
      ((report g _).1.mpr ⟨j,rfl,w⟩)⟩
  rintro ⟨h,w⟩
  have a : alarm x y (anchor (4*k+1)) := ⟨k,rfl,h⟩
  refine ⟨(report g _).1.mpr a,(report g _).2.mpr a,?_⟩
  intro t l
  rw [(report g _).1,(report g _).2]
  have s : ¬alarm x y t := by
    rintro ⟨j,e,q⟩
    exact w j (by unfold anchor period at *;omega) q
  exact ⟨s,s⟩

theorem raw (w v : List Bool) :
    let p := inputs (finite w) (finite v)
    ∃e : Encoding,Ready (e.row (tape 6)) p 0 6 ∧ Ready (e.row (tape 3)) p 0 3 ∧
      Date.quiet (e.row (tape 3)) ∧ ∀t,(found (e.row (tape 6)) t ↔ alarm (finite w) (finite v) t) ∧
        (detector.fires (run (e.row (tape 6)) t) ↔ alarm (finite w) (finite v) t) := by
  let p := inputs (finite w) (finite v)
  have h (k : Nat) (l : 4*max w.length v.length≤k) : p k=(false,false) := by
    have a : finite w (k/4)=false := by
      rw [finite,List.getElem?_eq_none (show w.length≤k/4 by omega)];rfl
    have b : finite v (k/4)=false := by
      rw [finite,List.getElem?_eq_none (show v.length≤k/4 by omega)];rfl
    simp [p,inputs,laneX,laneY,a,b]
  have r : ∀k,4*max w.length v.length≤k → p (k+1)=p k := by
    intro k l
    rw [h k l,h _ (by omega)]
  obtain ⟨e,u⟩ := installation (by decide : 0<1) r
  have a : Ready (e.row (tape 6)) p 0 6 := u _
  have b : Ready (e.row (tape 3)) p 0 3 := u _
  exact ⟨e,a,b,control b,report a⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Compare
