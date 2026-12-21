import Rule30.GridRevisitMajorityTrailPhaseSwitch

/-!
An outer OR distinguishes different shifts even after one independent ray has been inserted. Coincident state at the phase origin would impose a forbidden short period. If either copy has an outer zero there, the blank region instead fixes the origin.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {x y : Tape} {k r s p t : Nat}

def atPhase (x : Tape) (k r : Nat) := ∀i≤pin k,x i=steps spike r i

theorem atPhase.live (h : atPhase x k r) (t : Nat) (i : Nat) (l : i≤pin k) :
    steps x t i=steps spike (r+t) i := by
  rw [steps_add]
  exact Machine.Fixed.tickSame (n:=pin k+1) (fun j u=>h j (by omega)) t i (by omega)

theorem atPhase.shift (h : atPhase x k r) (t : Nat) :
    atPhase (steps x t) k (r+t) := h.live t

theorem atPhase.trim (h : atPhase x k (r+2^(k+1))) :
    atPhase x k r := fun i l=>(h i l).trans (reset k r i l)

theorem atPhase.restart (h : atPhase x k r) (l : r<2^(k+1)) :
    aligned (steps x (2^(k+1)-r)) k := by
  have t:=h.shift (2^(k+1)-r)
  rw [show r+(2^(k+1)-r)=0+2^(k+1) by omega] at t
  exact t.trim

theorem present_agree (h : ∀i≤pin k+1,x i=y i) (t : Nat) :
    present x k t=present y k t := by
  have e:=Machine.Fixed.tickSame (n:=pin k+2) (fun j u=>h j (by omega)) t
  rw [present,present,e _ (by omega),e _ (by omega)]

theorem present_blank (h : aligned x k) (a : x (pin k+1)=false) (l : 2*t<pin k) :
    present x k t=false := by
  have e : ∀i≤pin k+1,x i=spike i := by
    intro i w
    by_cases g : i≤pin k
    · exact h i g
    rw [show i=pin k+1 by omega,a];simp [spike]
  rw [present_agree e,present,(front _).2 _ (by omega),(front _).2 _ l];rfl

theorem anchored (l : 0<k) (a : 0<r) (b : r<2^(k+1))
    (h : aligned x k) (f : atPhase y k r) (e : ∀t,present x k t=present y k t) :
    x (pin k+1)=true := by
  cases z : x (pin k+1)
  · apply False.elim;apply unique_blank l a b
    intro t g
    have q:=present_blank h z g
    rw [e,present,f.live t (pin k) (by omega)] at q
    exact (Bool.or_eq_false_iff.mp q).2
  rfl

theorem no_period (l : 0<k) (a : 0<r) (b : r<2^(k+1)) (h : aligned x k)
    (e : ∀t,present x k t=present x k (t+r)) : False := by
  obtain ⟨u,v,w⟩ := residue a b
  obtain ⟨j,o⟩ := available l h
  have p := multiple e u j
  rw [o,w,←Nat.add_assoc,present,h.live _ _ (Nat.le_refl _)] at p
  have q : ∀t,steps spike t (pin k)=steps spike (t+2^(k+1)) (pin k) :=
    fun t=>(reset _ _ _ (Nat.le_refl _)).symm
  rw [←multiple q,flip] at p
  rw [present,h.live _ _ (Nat.le_refl _)] at o
  have z := (Bool.or_eq_false_iff.mp o).2
  simp [z] at p

theorem present_add (x : Tape) (k p t : Nat) :
    present (steps x p) k t=present x k (p+t) := by rw [present,present,steps_add]

theorem different_shifts (l : 0<k) (a : r<s) (b : s<2^(k+1))
    (h : atPhase x k r) (f : atPhase y k s) (e : ∀t,present x k t=present y k t) : False := by
  let u := 2^(k+1)-r
  let v := 2^(k+1)-s
  have c : r<2^(k+1) := by omega
  have g : aligned (steps x u) k := h.restart c
  have m : aligned (steps y v) k := f.restart b
  have t : atPhase (steps y u) k (s-r) := by
    have w:=f.shift u
    rw [show s+u=s-r+2^(k+1) by unfold u;omega] at w
    exact w.trim
  have z : atPhase (steps x v) k (r+v) := h.shift v
  have xv := anchored l (by omega) (by omega) g t
      (fun j=>by rw [present_add,present_add,e])
  have yv := anchored l (by unfold v;omega) (by unfold v;omega) m z
      (fun j=>by rw [present_add,present_add,e])
  have eq : ∀i≤pin k+1,steps x u i=steps y v i := by
    intro i w
    by_cases d : i≤pin k
    · exact (g i d).trans (m i d).symm
    rw [show i=pin k+1 by omega,xv,yv]
  apply no_period l (r:=s-r) (by omega) (by omega) g
  intro j
  rw [present_agree eq (j+(s-r)),present_add,present_add,←e,
    show v+(j+(s-r))=u+j by unfold v u;omega]

end Trail.Phase

end Rule30.Grid.Revisit.Majority
