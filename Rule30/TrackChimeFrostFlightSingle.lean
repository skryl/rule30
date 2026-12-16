import Rule30.TrackChimeFrostFlightPrefix

/-! A singleton produces a nested family of unfiltered physical
packet clocks. Every ordinary tick is a candidate launch. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def spark : Row := fun i => decide (i=15)

theorem edgeSpark : Center.Edge spark 15 :=
  ⟨rfl,fun i l => decide_eq_false (by omega)⟩

theorem anchor (n : Nat) : restored spark n 15 := by
  induction n with
  | zero => intro y h;rw [Ruler.origin]
  | succ n ih =>
    rw [restored,Ruler.add]
    intro y l
    rw [Ruler.frame,run,run,Rule30.step,show y+↑(1:Nat)-1=y by omega,
      ih y l,ih _ (by omega),ih _ (by omega),localRule]
    simp [spark,show y+1≠15 by omega,show y+1+1≠15 by omega]

theorem born (n : Nat) : left spark n 0=true :=
  valid edgeSpark (anchor _) _ (by intro u a b;omega)

def free : Wire := fun _ => true

variable (p : CTS.Program) (w : Word)

def single : Layout p w where
  bits := spark
  first := edgeSpark
  last := by
    intro i l
    have := Frost.size p w
    exact decide_eq_false (by omega)

local instance chosen (p : CTS.Program) (w : Word) : Layout p w := single p w

theorem qualify (n r : Nat) (h : reaches spark n (addr p w r)) :
    Slate.start p w n=true := by
  rw [Slate.start,decide_eq_true_eq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _))
    (authentic p w n r (anchor n) h)

theorem arrivals (n r : Nat) :
    reaches spark n (addr p w r) ↔ 2^(origin p w+r) ∣ n := by
  refine ⟨authentic _ _ _ _ (anchor n),?_⟩
  rintro ⟨b,h⟩
  have s := launched p w n r b h
  apply (present _ _ _ _ s).mpr
  by_cases l : b=0
  · rw [l,Nat.mul_zero] at h
    subst n
    apply (powered _ _ _ _).mpr
    refine ⟨s,fun k _ => ?_⟩
    have f : Pulse.Signal (row p w) 0 (-↑k) false := by simp [Pulse.Signal,Ruler.frame,run]
    have g := Pulse.edge f (k/2+8)
    rw [front (edge p w) k _ (by decide),decide_eq_true rfl,Bool.xor_false] at g
    rw [echo,Nat.add_assoc,show lane 0 k 8=Pulse.column 0 (-↑k) (k/2+8) by
      unfold lane Pulse.column;omega]
    exact g
  obtain ⟨k,c,y,z⟩ := Sieve.valuation b (by omega)
  rw [y,←Nat.mul_assoc,←Nat.pow_add,Nat.add_assoc] at h
  apply (runTo _ _ _ _ _ h z _).mpr
  by_cases g : k=0
  · rw [g,Nat.add_zero];exact Nat.le_refl _
  exact Nat.le_of_lt (strict _ _ _ _ (by omega))

theorem departures (n r : Nat) :
    fails spark n (addr p w r) ↔ ∃b,n=2^(origin p w+r)*b ∧ b%2=1 := by
  constructor
  · intro h
    have a := qualify p w _ _ h.1
    exact (gateAt (current p w) r n).mp ((stop _ _ _ _ a).mp h)
  rintro ⟨b,e,g⟩
  exact (stop _ _ _ _ (launched _ _ _ _ _ e)).mpr
    ((fired _ _ _ _).mpr ⟨_,b,rfl,e,g⟩)

theorem unfiltered (n u r : Nat)
    (h : Reply spark (Slate.start p w) (addr p w r) n u) :
    Reply spark free (addr p w r) n u :=
  ⟨h.1,h.2.1,rfl,h.2.2.2.1,fun m a b _ s =>
    h.2.2.2.2 m a b (qualify p w _ _ s) s⟩

theorem fresh (i k : Nat) (h : HiddenTile.Ivy.Fifo.line p w i≠[]) :
    Reply spark free (post p w i) (visit p w i (pick p w i k)) (visit p w (i+1) k) :=
  unfiltered _ _ _ _ _ (physicalReply p w i k h)

end Rule30.TrackChime.Frost.Flight
