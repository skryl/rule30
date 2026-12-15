import Rule30.CompassGrowthCounterCompareSwitch

/-!
Two concrete prefixes. Drain n units by n DECJZ instructions,
or transfer n units by alternating DECJZ and INC. Either register
can be selected, the other initial register is arbitrary and the
zero exit can enter an arbitrary continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Guard (slot stamp address)
open Two (Instr)

def point {k : Nat} (yAxis : Bool) (q : Label k) (x y : Nat) : State k :=
  if yAxis then ⟨q,y,x⟩ else ⟨q,x,y⟩

def dec {k : Nat} (yAxis : Bool) (r z : Label k) : Instr (Label k) :=
  if yAxis then .decY r z else .decX r z

def credit {k : Nat} (yAxis : Bool) (q : Label k) : Instr (Label k) :=
  if yAxis then .incX q else .incY q

variable {k : Nat} {p : Program k} {a : Bool} {q r z : Label k}

theorem label (a : Bool) (q : Label k) (x y : Nat) : (point a q x y).pc=q := by cases a <;> rfl
theorem sum (a : Bool) (q : Label k) (x y : Nat) : total (point a q x y)=x+y := by
  cases a <;> simp [point,total,Nat.add_comm]

theorem tested (e : p q=dec a r z) (x y : Nat) : amount p (point a q x y)=x := by
  rw [amount,label,e]
  cases a <;> rfl

theorem decrement (e : p q=dec a r z) (x y : Nat) :
    Two.step p (point a q (x+1) y)=point a r x y := by
  rw [Two.step,label,e]
  cases a <;> simp [point,dec]

theorem increment (e : p r=credit a q) (x y : Nat) :
    Two.step p (point a r x y)=point a q x (y+1) := by
  rw [Two.step,label,e]
  cases a <;> rfl

theorem branch_at (e : p q=dec a r z) (x y : Nat) (b : Bool) :
    update p (point a q x y) b=if b then point a z x y else point a r (x-1) y := by
  rw [update,label,e]
  cases a <;> cases b <;> rfl

theorem drain_path (e : p q=dec a q z) (n x y : Nat) :
    current p (point a q (n+x) y) n=point a q x y := by
  unfold current source
  induction n with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [Nat.succ_add,iterateSource,decrement e]
    exact ih

theorem transfer_path (e : p q=dec a r z) (f : p r=credit a q) (n x y : Nat) :
    current p (point a q (n+x) y) (2*n)=point a q x (y+n) := by
  unfold current source
  induction n generalizing y with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [Nat.succ_add,Nat.mul_succ,iterateSource,decrement e,iterateSource,increment f,ih,
      show y+1+n=y+(n+1) by omega]

def Stable (k m : Nat) := k%2=0 ∨ 2*m+4≤size k

theorem parity {c : State k} (i : Nat) (a : 2*total (current p c i)+4≤size k) :
    address p c i%2=size k%2 := by
  let z := save p (current p c i)
  obtain ⟨w,e⟩ := (Guard.stage p c i).canonical
  have f : (state (initial p c) i).width=(Fast.reference (program p) w z).bound :=
    e.trans (Fast.measured_at _ _ _).2.symm
  have y : total z=total (current p c i) := rfl
  rw [address,Fast.Delay.power,f,(Fast.index (program p) w z).1,Nat.add_sub_cancel,level,
    Delay.logarithm,y,Nat.max_eq_right a]
  omega

theorem fixed {c : State k} (i : Nat) (a : Stable k (total c))
    (h : ∀ j≤i, total (current p c j)≤total c) : address p c i=slot p c i := by
  rcases a with l|l
  · exact Guard.location _ _ l _
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := Guard.growth p c i
    have y := ih (fun j f => h j (by omega))
    have e (j : Nat) (f : j≤i+1) : address p c j%2=size k%2 :=
      parity _ (by have := h j f;omega)
    have d := e i (by omega)
    have b := e (i+1) (by omega)
    unfold Guard.slot at *
    omega

structure Result (p : Program k) (a : Bool) (q r z : Label k) (i n x y w : Nat) : Prop
    extends Direct p (point a q (n+x) y) i n q (x+w) where
  at_test : current p (point a q (n+x) y) i=point a q x w
  instruction : p q=dec a r z

theorem result (e : p q=dec a r z) {n i x y w : Nat} (g : 0<i)
    (h : Stable k (n+x+y)) (s : ∀ j≤i, total (current p (point a q (n+x) y) j)≤n+x+y)
    (u : current p (point a q (n+x) y) i=point a q x w) :
    Result p a q r z i n x y w := by
  have b : address p (point a q (n+x) y) i=slot p (point a q (n+x) y) i :=
    fixed i (by rwa [sum]) (by rwa [sum])
  refine ⟨⟨⟨b,?_,?_⟩,by rw [u,label],by rw [u,sum],g⟩,u,e⟩
  · rw [active,u,tested e,tested e,Nat.add_comm]
  rw [u,label,e]
  cases a <;> rfl

theorem drain (e : p q=dec a q z) {n x y : Nat} (g : 0<n)
    (h : Stable k (n+x+y)) : Result p a q q z n n x y y := by
  refine result e g h ?_ (drain_path e _ _ _)
  intro j l
  rw [show n+x=j+(n+x-j) by omega,drain_path e,sum]
  omega

theorem transfer (e : p q=dec a r z) (f : p r=credit a q) {n x y : Nat}
    (g : 0<n) (h : Stable k (n+x+y)) : Result p a q r z (2*n) n x y (y+n) := by
  refine result e (by omega) h ?_ (transfer_path e f _ _ _)
  intro j l
  let d := j/2
  have b : d≤n := by unfold d;omega
  have u : current p (point a q (n+x) y) (2*d)=point a q (n+x-d) (y+d) := by
    rw [show n+x=d+(n+x-d) by omega,transfer_path e f]
    congr 2 <;> omega
  by_cases r0 : j=2*d
  · rw [r0,u,sum];omega
  have v : current p (point a q (n+x) y) j=
      Two.step p (current p (point a q (n+x) y) (2*d)) := by
    rw [show j=2*d+1 by unfold d at *;omega,current,source,Stop.successor]
    rfl
  rw [v,u,show n+x-d=n+x-d-1+1 by unfold d at *;omega,decrement e,sum]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
