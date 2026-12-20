import Rule30.TrackSpoolQuadCut

/-! A one-site intervention in the first or second selected
singleton slot changes the corresponding scanning bit. The
remaining copies continue to transmit that difference. -/
namespace Rule30.TrackSpool.Quad.Cut
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross Column)
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

def Opposite (v : Bool) (q a : Q) :=
  if v then a.lo=q.lo ∧ a.hi=(!q.hi) else a.lo=(!q.lo)
def Changed (v : Bool) (q : Q) (w : Word) (i : Nat) (r : Q) :=
  ∃a, Opposite v r a ∧
    (cross (rows v (code q)) (hit (before v (code q) w) i)).1=rows v (code a)
def offset (v : Bool) := if v then 24 else 59
def panelNo (v : Bool) := if v then 8 else 2
def localPos (v : Bool) := 304*panelNo v+offset v

variable {v b p : Bool} {q a r t : Q} {w u P : Word} {i m n : Nat}

theorem projected (d : Opposite v q a) (w : Word) :
    before v (code q) w=before v (code a) w := by
  cases v
  · rw [raw,raw]
  simp only [Opposite,↓reduceIte] at d
  rcases q with ⟨l,h⟩
  rcases a with ⟨j,k⟩
  change j=l ∧ k=(!h) at d
  obtain ⟨rfl,rfl⟩ := d
  cases j <;> cases h <;> rfl

theorem prepended (f : (cross (code q) w).1=code a) (d : Changed v a u i r) :
    Changed v q (w++u) (w.length+i) r := by
  obtain ⟨t,g,h⟩ := d
  refine ⟨t,g,?_⟩
  rw [append v f,←length v (code q) w,right,Cross.join,projection v f]
  exact h

theorem extended (d : Changed v q w i r) (l : i<w.length)
    (f : (cross (code q) w).1=code r)
    (k : ∀a,Opposite v r a → ∃b,Opposite v t b ∧ (cross (code a) u).1=code b) :
    Changed v q (w++u) i t := by
  obtain ⟨c,g,h⟩ := d
  obtain ⟨b,p,y⟩ := k c g
  refine ⟨b,p,?_⟩
  rw [append v f,left _ _ (by rwa [length]),Cross.join,h,projected g]
  exact projection v y

theorem turned (d : Opposite v q a) : Opposite v (rotate q) (rotate a) := by
  cases v
  · simp [Opposite,rotate] at d ⊢;exact d
  simp only [Opposite,↓reduceIte] at d
  simp [Opposite,rotate,d.1,d.2]

theorem sent (P : Word) (p : Bool) (m : Nat) (d : Opposite v q a) (b : Bool) :
    Opposite v (update P p m q b) (update P p m a b) := by
  rw [update,update]
  split
  · exact d
  cases b
  · exact turned d
  cases v
  · exact d
  simp only [Opposite,↓reduceIte] at d
  simp [step,flip,Opposite,d.1,d.2]

theorem contact (v : Bool) (q : Q) (b : Bool)
    (k : v=true → q.lo=false ∧ b=false) :
    Changed v q (pair b) (offset v) (rotate q) := by
  cases v
  · refine ⟨if b then q else rotate (rotate q),?_,?_⟩
    · cases b <;> simp [Opposite,rotate]
    rw [raw]
    rcases q with ⟨a,h⟩
    cases a <;> cases h <;> cases b <;> decide +kernel
  obtain ⟨d,rfl⟩ := k rfl
  rcases q with ⟨l,h⟩
  change l=false at d
  subst l
  refine ⟨rotate ⟨false,!h⟩,?_,?_⟩
  · unfold Opposite; cases h <;> decide
  cases h <;> decide +kernel

theorem activated (v : Bool) (q : Q) (b : Bool)
    (k : v=true → q.lo=false ∧ b=false) :
    Changed v q (tile b) (offset v) q := by
  have same (c : Q) : turn (rotate c) 3=c := by
    rcases c with ⟨l,h⟩
    cases l <;> cases h <;> rfl
  apply extended (u:=Cross.fill (pair b) 3) (contact v q b k)
    (by rw [pairWidth];cases v <;> decide) (pairNext q b)
  intro a f
  have h : Opposite v (turn (rotate q) 3) (turn a 3) := turned (turned (turned f))
  rw [same] at h
  exact ⟨_,h,four _ _ _⟩

theorem hold (q : Q) (b : Bool) (n : Nat) :
    (cross (code q) (Cross.fill (tile b) n)).1=code q := by
  induction n with
  | zero => rfl
  | succ n ih => exact combine (neutral q b) ih

theorem patchHit (v : Bool) (q : Q) (b : Bool)
    (k : v=true → q.lo=false ∧ b=false) (l : panelNo v<n) :
    Changed v q (Cross.fill (tile b) n) (localPos v) q := by
  have aux (i : Nat) (f : i<n) :
      Changed v q (Cross.fill (tile b) n) (304*i+offset v) q := by
    clear l
    induction i generalizing n with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      cases n with
      | zero => omega
      | succ n =>
        apply extended (u:=Cross.fill (tile b) n) (activated v q b k)
          (by rw [tileWidth];cases v <;> decide) (neutral q b)
        exact fun a g => ⟨a,g,hold a b n⟩
    | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
        have a := prepended (neutral q b) (ih (n:=n) (by omega))
        rw [tileWidth] at a
        rw [show 304*(i+1)+offset v=304+(304*i+offset v) by omega];exact a
  exact aux _ l

theorem fired (P : Word) (p : Bool) (m : Nat) (v : Bool) (q : Q) (b : Bool)
    (k : v=true → q.lo=false ∧ b=false) (l : panelNo v<n) :
    Changed v q (layer P p n m b) (localPos v) (update P p m q b) := by
  apply extended (u:=tail P p m b) (patchHit v q b k l) _ (hold q b n)
  · exact fun a g => ⟨_,sent P p m g b,progress P p m a b⟩
  rw [Cross.size,tileWidth,localPos]
  have h : offset v<304 := by cases v <;> decide
  omega

end Rule30.TrackSpool.Quad.Cut
