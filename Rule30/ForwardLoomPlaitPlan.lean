import Rule30.ForwardLoomPlaitPair

/-! The command substituting for a left or right raw digit
depends only on its own operand and location. After the scan a
single common release enters a repeating listening control. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine

def endAt (n : Nat) := 13*n+1
def render (a b : Nat → List Bool) (n : Nat) : Stream := fun k =>
  if k<13*n then cycle (a (k/13)) (b (k/13)) (k%13)
  else if k=13*n then .release else .probe
def plan (i j n : Nat) := render (raw i) (raw j) n
def result (e : Bool) : Phase := if e then 4 else 0

variable {i j k n r : Nat}

theorem visit (i j : Nat) (l : k<n) (b : r<13) :
    plan i j n (13*k+r)=cycle (raw i k) (raw j k) r := by
  rw [plan,render,if_pos (by omega),show (13*k+r)/13=k by omega,
    show (13*k+r)%13=r by omega]

theorem leftOnly (i j : Nat) (l : k<n) (b : r<6) :
    plan i j n (13*k+r)=command false (raw i k) r := by
  rw [visit _ _ l (by omega),cycle,if_pos b]

theorem rightOnly (i j : Nat) (l : k<n) (b : r<6) :
    plan i j n (13*k+(6+r))=command true (raw j k) r := by
  rw [visit _ _ l (by omega),cycle,if_neg (by omega),if_pos (by omega),
    Nat.add_sub_cancel_left]

theorem blank (i j : Nat) (l : k<n) : plan i j n (13*k+12)=.reset := by
  rw [visit _ _ l (by decide),cycle,if_neg (by decide),if_neg (by decide)]

theorem window (i j : Nat) (l : k<n) (h : r≤13) :
    eval (plan i j n) 3 (13*k+r)=
      eval (packet (decide (k=0)) (label i k) (label j k)) (eval (plan i j n) 3 (13*k)) r := by
  rw [←describe]
  exact split _ _ _ _ _ (fun u v => visit _ _ l (by omega))

theorem scan (i j : Nat) (l : k≤n) :
    eval (plan i j n) 3 (13*k)=start (intact i j k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,window _ _ (by omega) (Nat.le_refl _),ih (by omega),outcome,intact]

theorem transfer (i j n : Nat) :
    eval (plan i j n) 3 (endAt n)=result (intact i j n) := by
  have e : plan i j n (13*n)=.release := by rw [plan,render,if_neg (by omega),if_pos rfl]
  rw [endAt,eval,e,scan _ _ (Nat.le_refl _)]
  cases intact i j n <;> rfl

theorem listening (i j n k : Nat) : plan i j n k=.probe ↔ endAt n≤k := by
  rw [plan,render,endAt]
  split
  · exact iff_of_false (noProbe _ _ _) (by omega)
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem repeats (i j n : Nat) : Repeats (control (plan i j n)) (6*endAt n) 6 := by
  refine ⟨by decide,fun k l => ?_⟩
  rw [control,control,(listening _ _ _ _).mpr (by omega),
    (listening _ _ _ _).mpr (by omega),Nat.add_mod_right]

theorem latched (i j : Nat) (l : endAt n≤k) :
    eval (plan i j n) 3 k=result (intact i j n) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero => exact transfer _ _ _
  | succ r ih =>
    rw [←Nat.add_assoc,eval,(listening _ _ _ _).mpr (by omega),ih]
    cases intact i j n <;> rfl

theorem selected (i j n t : Nat) :
    active (control (plan i j n) t) (state (control (plan i j n)) 0 3 t) ↔
      ∃k,t=6*k ∧ endAt n≤k ∧ intact i j n=true := by
  rw [probeAt]
  have h (e : Bool) : result e=4 ↔ e=true := by cases e <;> decide
  constructor
  · rintro ⟨k,rfl,a,b⟩
    rw [listening] at a
    rw [latched _ _ a,h] at b
    exact ⟨k,rfl,a,b⟩
  rintro ⟨k,rfl,a,b⟩
  exact ⟨k,rfl,(listening _ _ _ _).mpr a,by rw [latched _ _ a,h,b]⟩

end Rule30.ForwardLoom.Plait
