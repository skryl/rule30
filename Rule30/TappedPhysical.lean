import Rule30.Tapped

namespace Rule30.Ruler.Tapped
variable (e : Engine) (i t : Nat)

def atStep (k : Nat) := t+e.spacing i*k
def row (k : Nat) := frame e.x (atStep e i t k)
def bitAt (n k : Nat) := row e i t k (e.fromSite n)

theorem pos : 0 < e.spacing i := by
  have a : 0 < e.period := Nat.lt_of_le_of_lt (Nat.zero_le _) e.fast
  exact Nat.mul_pos (by decide) (Nat.mul_pos a (Nat.pow_pos (by decide)))

theorem order {a b : Nat} (lt : a < b) : e.fromSite b < e.fromSite a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h : e.fromSite (b+1) < e.fromSite b := e.order b
    by_cases eq : a=b
    · rw [eq];exact h
    exact Int.lt_trans h (ih (by omega))

theorem step_row (k m : Nat) :
    frame (row e i t k) (e.spacing i*m) = row e i t (k+m) := by
  rw [row,row,← add,atStep,atStep,Nat.mul_add,Nat.add_assoc]

theorem anti_at (n : Nat) : Anti (bitAt e i t (i+n)) (2^n) := by
  intro k
  have step : e.spacing (i+n) = e.spacing i*2^n := by
    simp only [Engine.spacing,Nat.pow_add,Nat.mul_assoc]
  have change := (e.shift (i+n) (t+e.spacing i*k)).1
  rw [step] at change
  rw [bitAt,bitAt,row,row,atStep,atStep,Nat.mul_add,
    show t+(e.spacing i*k+e.spacing i*2^n)=e.spacing i*2^n+(t+e.spacing i*k) by omega]
  exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ change

def wires : Tracks where
  a := bitAt e i t i
  b := bitAt e i t (i+1)
  d := bitAt e i t (i+2)
  z := bitAt e i t (i+3)
  a1 := anti_at e i t 0
  b2 := anti_at e i t 1
  d4 := anti_at e i t 2
  z8 := anti_at e i t 3

theorem later (r : Nat) :
    (wires e i t).later r = wires e i (atStep e i t r) := by
  have v (j : Nat) :
      (fun k => bitAt e i t j (r+k)) = bitAt e i (atStep e i t r) j := by
    funext k
    simp [bitAt,row,atStep,Nat.mul_add,Nat.add_assoc]
  simp only [wires,Tracks.later,v]

theorem calibrate : ∃ r < 8, (wires e i (atStep e i t r)).Good := by
  obtain ⟨r,lt,h⟩ := (wires e i t).calibrate
  exact ⟨r,lt,later e i t r ▸ h⟩

def X (c : Code) (x : Row) := c.X (x (e.fromSite i)) (x (e.fromSite (i+2)))
def Y (c : Code) (x : Row) :=
  c.Y (x (e.fromSite i)) (x (e.fromSite (i+1))) (x (e.fromSite (i+3)))

theorem read (n : Nat) :
    X e i (wires e i t).code (row e i t n) = (wires e i t).X n ∧
    Y e i (wires e i t).code (row e i t n) = (wires e i t).Y n := ⟨rfl,rfl⟩

theorem row16 (n : Nat) : ∀ j ≥ e.fromSite (i+3), row e i t (n+16) j = row e i t n j := by
  have h : e.spacing (i+4) = e.spacing i*16 := by
    simp only [Engine.spacing,Nat.pow_add,Nat.mul_assoc]
  have p := (e.shift (i+4) (atStep e i t n)).2
  rw [h] at p
  have lt := order e (a:=i+3) (b:=i+4) (by omega)
  unfold row atStep at *
  rw [Nat.mul_add,show t+(e.spacing i*n+e.spacing i*16)=e.spacing i*16+(t+e.spacing i*n)
    by omega]
  exact fun j hj => p j (by change j > e.fromSite (i+4);omega)

def Interface (c : Code) (pol : Bool) :=
  ∀ k,
    let x := row e i t k
    let y := row e i t (k+1)
    (X e i c y = (X e i c x+1)%4 ∨ X e i c y = (X e i c x+3)%4) ∧
    (X e i c x=0 → Y e i c y=(Y e i c x+3)%4) ∧
    (X e i c x=2 → Y e i c y=
      (if pol then (5-Y e i c x)%4 else 3-Y e i c x))

theorem controller (ok : (wires e i t).Good) :
    Interface e i t (wires e i t).code (change (wires e i t).z 0) := by
  intro k
  dsimp only
  rw [(read e i t k).1,(read e i t k).2,(read e i t (k+1)).1,(read e i t (k+1)).2]
  refine ⟨?_,(wires e i t).branches ok k⟩
  rw [(wires e i t).direction]
  split <;> simp

/-- A code works immediately, even at an arbitrary arrival time. The
eight-step bound in calibrate is for measuring the fixed polarities. -/
theorem ready : ∃ c p, Interface e i t c p := by
  obtain ⟨r,lt,ok⟩ := calibrate e i t
  let c := (wires e i (atStep e i t r)).code
  let p := change (wires e i (atStep e i t r)).z 0
  refine ⟨c,p,?_⟩
  intro k
  have obs (n : Nat) : ∀ j ≥ e.fromSite (i+3),
      row e i (atStep e i t r) (n+16-r) j = row e i t n j := by
    unfold row atStep
    rw [Nat.add_assoc,← Nat.mul_add,show r+(n+16-r)=n+16 by omega]
    exact row16 e i t n
  have same (n : Nat) :
      X e i c (row e i (atStep e i t r) (n+16-r)) = X e i c (row e i t n) ∧
      Y e i c (row e i (atStep e i t r) (n+16-r)) = Y e i c (row e i t n) := by
    have a := order e (a:=i) (b:=i+3) (by omega)
    have b := order e (a:=i+1) (b:=i+3) (by omega)
    have d := order e (a:=i+2) (b:=i+3) (by omega)
    unfold X Y
    rw [obs n _ (by omega),obs n _ (by omega),obs n _ (by omega),obs n _ (by omega)]
    exact ⟨rfl,rfl⟩
  have h := controller e i _ ok (k+16-r)
  dsimp only at h ⊢
  rw [show k+16-r+1=k+1+16-r by omega,(same k).1,(same k).2,
      (same (k+1)).1,(same (k+1)).2] at h
  exact h

/-- A diagnostic changes one logical tap. Non-tap sites in a finite
interval may also change. -/
def OneTap (x y : Row) :=
  ∀ j, y (e.fromSite j) = (x (e.fromSite j) ^^ decide (j=i))

theorem swap_one : OneTap e i (frame e.x t) (e.swapBlock i t) := by
  intro j
  by_cases eq : j=i
  · rw [eq]
    have a := e.source_changed i t
    simp only [decide_true,Bool.xor_true]
    exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ a
  rw [e.untouched i t]
  · simp [eq]
  rcases Nat.lt_or_gt_of_ne eq with lt|gt
  · exact .inr (order e lt)
  by_cases s : j=i+1
  · rw [s]
    exact .inl (Int.le_refl _)
  exact .inl (Int.le_of_lt (order e (a:=i+1) (b:=j) (by omega)))

private theorem respond {x y : Row} {j : Int} (h : ∀ k > j, y k = x k) (n : Nat) :
    frame y n j = (y j ^^ (x j ^^ frame x n j)) := by
  by_cases eq : y j = x j
  · have sameAt := same (a:=j) (x:=y) (y:=x) (fun k hk => by
      by_cases e : k=j
      · rw [e];exact eq
      exact h k (by omega)) n j (Int.le_refl _)
    simp [eq,sameAt]
  exact (show ∀ a b c d : Bool, a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide)
    _ _ _ _ eq (front (x:=y) (y:=x) ⟨eq,h⟩ n).1

theorem high (ok : (wires e i t).Good) :
    let c := (wires e i t).code
    let x := frame e.x t
    let y := e.swapBlock (i+2) t
    let j := e.fromSite (i+3)
    OneTap e (i+2) x y ∧ X e i c x = 0 ∧ X e i c y = 2 ∧
    Y e i c x = Y e i c y ∧ x j=y j ∧
    frame x (e.spacing i) j ≠ frame y (e.spacing i) j := by
  let q := wires e i t
  let x := frame e.x t
  let y := e.swapBlock (i+2) t
  let j := e.fromSite (i+3)
  have one := swap_one e (i+2) t
  have b : x j = y j := by simpa [j] using (one (i+3)).symm
  have span : e.spacing (i+2)=e.spacing i*4 := by
    simp only [Engine.spacing,Nat.pow_add,Nat.mul_assoc]
  have alt : ∀ k > j, y k = row e i t 4 k := by
    intro k hk
    unfold y Engine.swapBlock
    split
    · rw [span,Nat.add_comm];rfl
    rw [row,atStep,Nat.add_comm,← span]
    exact ((e.shift (i+2) t).2 k (by change k > e.fromSite (i+2);change k > e.toSite (i+2) at hk;omega)).symm
  have own : x = row e i t 0 := by simp [x,row,atStep]
  have a := respond alt (e.spacing i)
  rw [← b,own,← Nat.mul_one (e.spacing i),step_row] at a
  have ne := q.split ok
  change (row e i t 0 j ^^ row e i t 1 j) ≠ (row e i t 4 j ^^ row e i t 5 j) at ne
  have c1 := order e (a:=i) (b:=i+3) (by omega)
  have c2 := order e (a:=i+2) (b:=i+3) (by omega)
  refine ⟨one,?_,?_,?_,b,?_⟩
  · change X e i q.code x = 0
    rw [own]
    exact q.compare.1
  · change X e i q.code y = 2
    unfold X
    rw [alt _ c1,alt _ c2]
    exact q.compare.2.1
  · unfold Y
    rw [one i,one (i+1),one (i+3)];simp
  change frame x (e.spacing i) j ≠ frame y (e.spacing i) j
  rw [own,← Nat.mul_one (e.spacing i),step_row,a]
  exact (show ∀ a b c d : Bool, (a ^^ b)≠(c ^^ d) → b≠(a ^^ (c ^^ d))
    by decide) _ _ _ _ ne


/-- Replace only the intervening code from D through B after the first
decrement. D itself stays equal. One or two reads later the update to
X changes, with both old X values exactly equal. -/
theorem feedback (ok : (wires e i t).Good) :
    let c := (wires e i t).code
    let y0 := frame e.x t
    let x := row e i t 1
    X e i c y0=0 ∧ Y e i c x=(Y e i c y0+3)%4 ∧
    ∃ y, OneTap e (i+1) x y ∧
      (∀ j, j ≤ e.fromSite (i+2) ∨ e.fromSite (i+1)<j → y j=x j) ∧
      X e i c x=X e i c y ∧ Y e i c x≠Y e i c y ∧
      ∃ d < 2,
        X e i c (frame x (e.spacing i*d))=X e i c (frame y (e.spacing i*d)) ∧
        X e i c (frame x (e.spacing i*(d+1)))≠X e i c (frame y (e.spacing i*(d+1))) := by
  let q := wires e i t
  let x := row e i t 1
  have own : frame e.x t = row e i t 0 := by simp [row,atStep]
  obtain ⟨r,hr,w,k,hk,_,old,diff⟩ := q.feedback
  let z := row e i t (1+r)
  let y : Row := fun j => if e.fromSite (i+2) ≤ j then z j else x j
  have dz : x (e.fromSite (i+2)) = z (e.fromSite (i+2)) :=
    (Bool.xor_left_inj ..).mp w
  have eq : ∀ j ≥ e.fromSite (i+2), y j=z j := fun j hj => if_pos hj
  have around (j : Int) (hj : j ≤ e.fromSite (i+2) ∨ e.fromSite (i+1)<j) :
      y j=x j := by
    unfold y
    split
    · by_cases f : j=e.fromSite (i+2)
      · exact f ▸ dz.symm
      have step : e.spacing i*r=e.spacing (i+1)*(r/2) := by
        rw [e.twice];rcases hr with rfl|rfl <;> omega
      unfold x z row atStep
      rw [Nat.mul_add,Nat.mul_one,step,show t+(e.spacing i+e.spacing (i+1)*(r/2))=
        e.spacing (i+1)*(r/2)+(t+e.spacing i) by omega]
      exact e.intact (i+1) (r/2) _ j (by change j>e.fromSite (i+1);omega)
    rfl
  have pa := order e (a:=i) (b:=i+1) (by omega)
  have pb := order e (a:=i+1) (b:=i+2) (by omega)
  have pz := order e (a:=i+2) (b:=i+3) (by omega)
  have pv : y (e.fromSite (i+1))= !x (e.fromSite (i+1)) := by
    rw [eq _ (by omega)]
    obtain ⟨a,v,_⟩ := q.apart hr 1
    unfold Tracks.v at v
    rw [a] at v
    exact (show ∀ b d p j : Bool,
      ((d ^^ p) ^^ j) = !((b ^^ p) ^^ j) → d=(!b) by decide) _ _ _ _ v
  dsimp only
  rw [own]
  refine ⟨q.compare.1,(q.branches ok 0).1 q.compare.1,y,?_,around,?_,?_,?_⟩
  · intro j
    by_cases s : j=i+1
    · simp only [s,decide_true,Bool.xor_true]
      exact pv
    rw [around,show decide (j=i+1)=false by simp [s],Bool.xor_false]
    rcases Nat.lt_or_gt_of_ne s with less|more
    · exact .inr (order e less)
    by_cases r : j=i+2
    · exact .inl (by rw [r];omega)
    exact .inl (Int.le_of_lt (order e (a:=i+2) (b:=j) (by omega)))
  · unfold X
    rw [around _ (.inr pa),around _ (.inl (Int.le_refl _))]
  · unfold Y
    rw [around _ (.inr pa),around _ (.inl (Int.le_of_lt pz)),pv]
    exact (show ∀ a b c d g h : Bool, num ((b ^^ d) ^^ (g && (a ^^ h))) c ≠
      num (((!b) ^^ d) ^^ (g && (a ^^ h))) c by decide) _ _ _ _ _ _
  have forward (m : Nat) :
      X e i q.code (frame y (e.spacing i*m))=q.X (1+m+r) := by
    unfold X
    rw [same eq _ _ (by omega),same eq _ _ (Int.le_refl _)]
    unfold z
    rw [step_row,show 1+r+m=1+m+r by omega]
    rfl
  refine ⟨k-1,by omega,?_,?_⟩
  · rw [step_row,forward,show 1+(k-1)=k by omega]
    exact old
  rw [step_row,forward,show 1+(k-1+1)=k+1 by omega]
  exact diff

end Rule30.Ruler.Tapped
