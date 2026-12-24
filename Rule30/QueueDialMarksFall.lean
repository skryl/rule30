import Rule30.QueueDialMarksRise

/-! To decrement a positive register, wait for two gaps at
least as large as that register. Keep the greatest gap strictly
between those events. The temporary register starts empty and
is overwritten only when a larger gap arrives. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def collect (x : Row) (s : Nat) : Nat → Nat → Prop
  | 0,q => q=0
  | d+1,q => ∃a z,collect x s d a ∧ signal x (s+d+1) z ∧ q=max a z

def fall (x : Row) (q s t r : Nat) :=
  ∃u,next x false q s u ∧ next x false q u t ∧ collect x u (t-u-1) r

theorem gathered {x : Row} {s d q : Nat} (g : collect x s d q) :
    (q=0 ∨ ∃t,s<t ∧ t≤s+d ∧ signal x t q) ∧
    ∀t z,s<t → t≤s+d → signal x t z → z≤q := by
  induction d generalizing q with
  | zero => exact ⟨.inl g,fun t z a b _ => False.elim (by omega)⟩
  | succ d ih =>
    obtain ⟨a,r,h,f,rfl⟩ := g
    obtain ⟨e,y⟩ := ih h
    constructor
    · by_cases l : a≤r
      · exact .inr ⟨s+d+1,by omega,by omega,by rw [show max a r=r by omega];exact f⟩
      rw [show max a r=a by omega]
      rcases e with e|⟨t,u,b,v⟩
      · exact .inl e
      exact .inr ⟨t,u,by omega,v⟩
    intro t z l b v
    by_cases e : t=s+d+1
    · subst t;have := singleton v f;omega
    have := y t z l (by omega) v;omega

variable (n : Nat) (j : Int)

theorem fills (s d : Nat) : ∃q,collect (field n j) s d q := by
  induction d with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨a,g⟩ := ih
    obtain ⟨z,h⟩ := existsAt n j (s+d+1)
    exact ⟨_,a,z,g,h,rfl⟩

theorem between (i u t r : Nat) (f : threshold (field n j) false (ray (i+1)) u)
    (h : next (field n j) false (ray (i+1)) u t)
    (c : collect (field n j) u (t-u-1) r) : r=ray i := by
  have e : t=u+2^(i+1) := (again _ _ _ _ _ _ f).mp h
  rw [Nat.pow_succ] at e
  have p := Nat.two_pow_pos i
  obtain ⟨l,g⟩ := gathered c
  have d : 2^(i+1)∣2^n+u := (pulse ..).mp f
  obtain ⟨k,a⟩ := d
  have y : 2^n+(u+2^i)=2^i*(2*k+1) := by
    rw [←Nat.add_assoc,a,Nat.pow_succ,Nat.mul_assoc,Nat.mul_succ]
  have lower := g (u+2^i) (ray i) (by omega) (by omega) ((raw _ _ _ _ _ y _).mpr rfl)
  apply Nat.le_antisymm _ lower
  rcases l with l|⟨v,m,b,z⟩
  · omega
  have upper := h.2.2 v m (by omega)
  have q := Nat.two_pow_pos n
  obtain ⟨a,d,x⟩ := Ruler.decompose (2^n+v) (by omega)
  rw [(raw _ _ _ _ _ x _).mp z] at *
  rcases Nat.lt_trichotomy a i with f|f|f
  · exact Nat.le_of_lt (Kite.ordered f)
  · subst a;exact Nat.le_refl _
  apply False.elim
  apply upper
  apply (pulse ..).mpr
  rw [x]
  exact (divides _ _ _).mpr f

theorem lowered (i s t r : Nat) :
    fall (field n j) (ray (i+1)) s t r ↔ t=second n s (i+1) ∧ r=ray i := by
  constructor
  · rintro ⟨u,g,h,c⟩
    exact ⟨(two n j false (i+1) s t).mp ⟨_,g,h⟩,between _ _ _ _ _ _ g.2.1 h c⟩
  rintro ⟨y,rfl⟩
  obtain ⟨u,g,h⟩ := (two n j false (i+1) s t).mpr y
  obtain ⟨r,c⟩ := fills n j u (t-u-1)
  rw [between _ _ _ _ _ _ g.2.1 h c] at c
  exact ⟨u,g,h,c⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
