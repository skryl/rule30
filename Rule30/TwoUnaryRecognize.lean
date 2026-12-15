import Rule30.TwoUnaryRead

/-!
A complete snapshot test. The reader rejects off-instruction rows
and every tick after a halt. It uses only the present row, its right
edge, the original payload length and a finite search limit. Any
successful answer is sound even when the limit is too small.
-/
namespace Rule30.Two.Unary
open Double.Live
open Double (Edge)
open Compare (PC)

/-- The initial payload length fixes the age. The two unary strings
then fix the original natural numbers independently. -/
theorem separated {w i j t u v s : Nat}
    (h : run (encoder.row (input i j w)) t=run (encoder.row (input u v w)) s) :
    t=s ∧ i=u ∧ j=v := by
  have a := after_edge w i j t
  rw [h] at a
  have e := Double.Edge.unique a (after_edge w u v s)
  have same : t=s := by omega
  subst s
  let r : Int := ↑(width w)+↑t
  have restore (x y : Nat) :
      Double.rewind (run (encoder.row (input x y w)) t) r t=encoder.row (input x y w) :=
    Double.rewind.exact (fun k l => (initial_edge w x y).2 k (by unfold r at l;omega))
  have q := restore i j
  rw [h,restore] at q
  have z := counts u v w (i+j+u+v)
  rw [q,(counts ..).1,(counts ..).2] at z
  exact ⟨rfl,by omega,by omega⟩

/-- The two possible instruction times of the countdown, then the
single stop time or the infinite progression of increment times. -/
def boundary (lt : Bool) (i j t : Nat) : Prop :=
  let n := t/64
  ((t%64=0 ∨ t%64=2) ∧ n≤min i j) ∨
    (t%64=59 ∧ min i j≤n ∧ (n=min i j ∨ j<i ∨ decide (i<j)≠lt))

instance (lt : Bool) (i j t : Nat) : Decidable (boundary lt i j t) := by
  unfold boundary
  infer_instance

theorem reached {lt : Bool} {w : Nat} {s : Config PC} {x : Row}
    (h : Rel lt w s x) :
    ∃ i j t, x=run (encoder.row (input i j w)) t ∧ boundary lt i j t := by
  cases h with
  | x i j n a b => exact ⟨i,j,64*n,rfl,by unfold boundary;omega⟩
  | y i j n a b => exact ⟨i,j,64*n+2,(run_add ..).symm,by unfold boundary;omega⟩
  | check i j b => exact ⟨i,j,64*i+2,(run_add ..).symm,by unfold boundary;omega⟩
  | stop i j b g => exact ⟨i,j,64*i+59,(run_add ..).symm,by unfold boundary;omega⟩
  | growX i j n b g =>
    exact ⟨i,j,64*i+(59+64*n),(run_add ..).symm,
      Or.inr ⟨by omega,by omega,Or.inr (Or.inr g)⟩⟩
  | growY i j n a =>
    exact ⟨i,j,64*j+(59+64*n),(run_add ..).symm,
      Or.inr ⟨by omega,by omega,Or.inr (Or.inl a)⟩⟩

private theorem exists_state {lt : Bool} (w i j t : Nat) (h : boundary lt i j t) :
    ∃ s, Rel lt w s (run (encoder.row (input i j w)) t) := by
  let n := t/64
  rcases h with ⟨p|p,b⟩|⟨p,b,q⟩
  · rw [show t=64*n by unfold n;omega]
    exact ⟨_,.x i j n (by unfold n;omega) (by unfold n;omega)⟩
  · by_cases a : n=i
    · rw [show t=64*i+2 by unfold n at *;omega,run_add]
      exact ⟨_,.check i j (by unfold n at *;omega)⟩
    rw [show t=64*n+2 by unfold n;omega,run_add]
    exact ⟨_,.y i j n (by unfold n at *;omega) (by unfold n at *;omega)⟩
  by_cases a : j<i
  · rw [show t=64*j+(59+64*(n-j)) by unfold n;omega,run_add]
    exact ⟨_,.growY i j (n-j) a⟩
  by_cases d : decide (i<j)=lt
  · have z : t/64=min i j := q.resolve_right (fun f => f.elim a (fun u => u d))
    rw [show t=64*i+59 by omega,run_add]
    exact ⟨_,.stop i j (by omega) d⟩
  rw [show t=64*i+(59+64*(n-i)) by unfold n;omega,run_add]
  exact ⟨_,.growX i j (n-i) (by omega) d⟩

theorem at_tick {lt : Bool} {w i j t : Nat} {s : Config PC} :
    Rel lt w s (run (encoder.row (input i j w)) t) ↔
      boundary lt i j t ∧ snapshot lt i j t=s := by
  constructor
  · intro h
    obtain ⟨u,v,n,a,b⟩ := reached h
    obtain ⟨rfl,rfl,rfl⟩ := separated a
    obtain ⟨u,v,n,d,e⟩ := corresponds h
    obtain ⟨rfl,rfl,rfl⟩ := separated d
    exact ⟨b,e⟩
  rintro ⟨b,rfl⟩
  obtain ⟨u,h⟩ := exists_state w i j t b
  obtain ⟨a,c,n,d,e⟩ := corresponds h
  obtain ⟨rfl,rfl,rfl⟩ := separated d
  rwa [e]

/-- None also covers insufficient search fuel. -/
def recognize (lt : Bool) (len : Nat) (x : Row) (e : Int) (k : Nat) :
    Option (Config PC) :=
  let t := (e-len).toNat
  let y := Double.rewind x e t
  let i := count y 57 k
  let j := count y 59 k
  if boundary lt i j t then read lt len x e k else none

theorem recognizes (lt : Bool) (w i j t k : Nat) (e : Int) (s : Config PC)
    (h : Edge (run (encoder.row (input i j w)) t) e) :
    recognize lt (width w) (run (encoder.row (input i j w)) t) e k=some s ↔
      i<k ∧ j<k ∧ Rel lt w s (run (encoder.row (input i j w)) t) := by
  have r := Double.Edge.unique h (after_edge w i j t)
  have p : Double.rewind (run (encoder.row (input i j w)) t) e t=encoder.row (input i j w) :=
    Double.rewind.exact (fun q l => (initial_edge w i j).2 q (by omega))
  simp only [recognize,show (e-↑(width w)).toNat=t by omega,p,
    (counts i j w k).1,(counts i j w k).2,read_at _ _ _ _ _ _ _ h,at_tick]
  by_cases a : i<k ∧ j<k
  · rw [if_pos a,Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    simp [a.1,a.2]
  rw [if_neg a]
  by_cases l : i<k
  · simp [show ¬j<k by omega]
  simp [l]

end Rule30.Two.Unary
