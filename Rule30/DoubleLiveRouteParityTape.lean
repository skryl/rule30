import Rule30.DoubleLiveRouteScale
import Rule30.DoubleLiveRouteWrite

/-!
A growth-sensitive qualification of the stationary alarm. The first
bead of each ruler pair is a periodic stripe, selected by the mode.
The second is a dyadic veto independent of the mode. The raw operand
is unchanged across modes and across all passes.
-/
namespace Rule30.Two.Scale.Switch
open Double.Live

def gate (mode : Bool) (k r : Nat) :=
  decide (k=0) ^^ decide (r/2%2=1) ^^ (mode && decide (k%2=1))

/-- The odd contacts select halt or reject. At an even contact,
the same stripe instead supplies the phase for the next pass. -/
def stripe (mode : Bool) (k r : Nat) :=
  if r%2=0 then decide (r/2%2=0) else gate mode k r

def ruler (mode : Bool) (m : Nat) : Train := fun t =>
  let a := t/2
  let k := a/Halve.width (cap 1 m)
  let j := (a%Halve.width (cap 1 m))/stretch 1 m
  if k≤(cap 1 m).log2 then
    if t%2=0 then stripe mode k (j/2^k) else !decide (Val j k)
  else false

def operand (m n : Nat) := Halve.data (cap 1 m) (size 1 m n)
def Ready (mode : Bool) (m n : Nat) (z : Row) :=
  Fits z (ruler mode m) (operand m n)

def slot (m k j : Nat) := 2*Halve.point (cap 1 m) k j

variable {mode : Bool} {m n k j t : Nat} {b : Train} {z : Row}

theorem ruler_at (mode : Bool) (a : j≤cap 1 m) (l : k≤(cap 1 m).log2) :
    ruler mode m (slot m k j)=stripe mode k (j/stretch 1 m/2^k) ∧
    ruler mode m (slot m k j+1)=(!decide (Val (j/stretch 1 m) k)) := by
  let M := cap 1 m
  have f : Halve.point M k j/Halve.width M=k := by
    rw [Halve.point,Nat.mul_add_div (show 0<Halve.width M by unfold Halve.width;omega),
      Nat.div_eq_of_lt (show j<Halve.width M by unfold Halve.width M;omega),Nat.add_zero]
  have e : Halve.point M k j%Halve.width M=j := by
    rw [Halve.point,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j<Halve.width M by
      unfold Halve.width M;omega)]
  unfold M at *
  simp [ruler,slot,f,e,l,show 2*Halve.point (cap 1 m) k j/2=Halve.point (cap 1 m) k j by omega,
    show (2*Halve.point (cap 1 m) k j+1)/2=Halve.point (cap 1 m) k j by omega]

def board (mode : Bool) (m n w : Nat) : Job where
  b := ruler mode m
  c := operand m n
  bound := Halve.size (cap 1 m)
  word := w
  stopB t a := by
    let M := cap 1 m
    have l : ¬t/2/Halve.width M≤M.log2 := by
      have u := (Nat.le_div_iff_mul_le (show 0<Halve.width M by unfold Halve.width;omega))
        |>.mpr (show (M.log2+1)*Halve.width M≤t/2 by
          rw [Nat.mul_comm];unfold Halve.size at a;unfold M;omega)
      omega
    unfold M at l
    simp [ruler,l]
  stopC := (Halve.ends _ _).2

private theorem boundary (h : n≤m) (a : operand m n t=true) (d : operand m n (t+1)=false) :
    ∃ k, k≤(cap 1 m).log2 ∧ t=slot m k (size 1 m n) := by
  let M := cap 1 m
  obtain ⟨k,j,l,e⟩ : ∃ k j, j≤M ∧ t/2=Halve.point M k j := by
    refine ⟨t/2/Halve.width M,t/2%Halve.width M,?_,?_⟩
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0<Halve.width M by unfold Halve.width;omega))
    rw [Halve.point,Nat.div_add_mod]
  have lim : k≤M.log2 := by
    have u : t/2/Halve.width M=k := by
      rw [e,Halve.point,Nat.mul_add_div (show 0<Halve.width M by unfold Halve.width;omega),
        Nat.div_eq_of_lt (show j<Halve.width M by unfold Halve.width;omega),Nat.add_zero]
    rw [← u]
    exact (of_decide_eq_true a).1
  unfold M at *
  obtain ⟨p,q⟩ := Halve.data_at _ (size 1 m n) _ _ l lim
  unfold operand at *
  by_cases f : t%2=0
  · rw [show t=2*Halve.point (cap 1 m) k j by omega,p,decide_eq_true_eq] at a
    rw [show t=2*Halve.point (cap 1 m) k j by omega,q,decide_eq_false_iff_not] at d
    exact ⟨k,lim,by rw [slot,show size 1 m n=j by omega];omega⟩
  rw [show t=2*Halve.point (cap 1 m) k j+1 by omega,q,decide_eq_true_eq] at a
  have u : j+1≤cap 1 m := Nat.le_trans a (fits 1 h)
  rw [show t+1=2*Halve.point (cap 1 m) k (j+1) by unfold Halve.point at *;omega,
    (Halve.data_at _ _ _ _ u lim).1,decide_eq_false_iff_not] at d
  omega

/-- Even an arbitrary replacement of every stripe bit can only enable
an alarm at the unique dyadic contact of this input. -/
def Veto (m : Nat) (b : Train) :=
  ∀ k j, j≤cap 1 m → k≤(cap 1 m).log2 →
    b (slot m k j+1)=(!decide (Val (j/stretch 1 m) k))

theorem qualified (a : Fits z b (operand m n)) (v : Veto m b) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ b (slot m k (size 1 m n))=true ∧ t=endTick 1 m n k+59 := by
  rw [Halve.alarm,a.event]
  have l := fits 1 h
  constructor
  · rintro ⟨s,rfl,p,q,u,w⟩
    obtain ⟨k,d,rfl⟩ := boundary h q w
    rw [v k _ l d,size,Nat.mul_div_cancel_left _ (long _ _)] at u
    exact ⟨k,by simpa using u,p,by unfold endTick Halve.tick slot;omega⟩
  rintro ⟨k,e,g,rfl⟩
  have d := Nat.le_trans (e.limit h) (logs 1 m)
  refine ⟨_,by unfold endTick Halve.tick;exact
    (show 128*Halve.point (cap 1 m) k (size 1 m n)+59=64*slot m k (size 1 m n)+59 by
      unfold slot;omega),g,?_,?_,?_⟩
  · rw [operand,slot,(Halve.data_at _ _ _ _ l d).1];exact decide_eq_true (Nat.le_refl _)
  · rw [v _ _ l d,size,Nat.mul_div_cancel_left _ (long _ _),decide_eq_true e];rfl
  rw [operand,slot,(Halve.data_at _ _ _ _ l d).2];exact decide_eq_false (Nat.lt_irrefl _)

theorem Ready.event (a : Ready mode m n z) (h : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ gate mode k (n/2^k)=true ∧ t=endTick 1 m n k+59 := by
  rw [qualified a (fun _ _ j k => (ruler_at mode j k).2) h]
  apply exists_congr
  intro k
  by_cases r : Val n k
  · rw [(ruler_at mode (fits 1 h) (Nat.le_trans (r.limit h) (logs 1 m))).1,
      size,Nat.mul_div_cancel_left _ (long _ _),stripe,if_neg (by have := r.2;omega)]
  simp only [r,false_and]

def positive (z : Row) := z (-123) ^^ (z (-57) || !z (-121))

theorem Ready.read (a : Ready mode m n z) (h : n≤m) (u : j≤size 1 m n) (l : k≤m.log2) :
    positive (run z (Halve.tick (cap 1 m) k j))=decide (j<size 1 m n) := by
  have s : Halve.tick (cap 1 m) k j=64*slot m k j := by unfold Halve.tick slot;omega
  have y := Route.raw (Fits.after a (slot m k j))
  obtain ⟨d,e⟩ := Halve.data_at _ (size 1 m n) k j
    (Nat.le_trans u (fits 1 h)) (Nat.le_trans l (logs 1 m))
  rw [positive,s,y.1,y.2.2.1,y.2.2.2.1]
  simp only [drop,Nat.add_zero,operand,slot,d,e,decide_eq_true u]
  cases ruler mode m (2*Halve.point (cap 1 m) k j) <;>
    cases ruler mode m (2*Halve.point (cap 1 m) k j+1) <;>
    cases decide (j<size 1 m n) <;> rfl

end Rule30.Two.Scale.Switch
