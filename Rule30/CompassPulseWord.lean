import Rule30.CompassPulseMask

/-!
Place raw data bits at distances 2, 4, ..., 2m from the source.
Every bit receives a neighbor that depends on that bit alone.
The rightmost high bit, if any, blocks the two leading paths.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Ruler (frame)

abbrev Word := List Bool

def bit (a : Word) (i : Nat) := a[i]?.getD false
def zero (a : Word) := a.all (!·)
def latency (a : Word) := a.length+2

def panel (a : Word) (d : Int) : Row := fun j =>
  let n := (d-j).toNat
  let t := n/2
  if t=0 then false else bit a (t-1) && (decide (n%2=0) || decide (t%2=0))

variable {a : Word} {x y : Row} {d w j : Int}

theorem panel.outside (h : d-1≤j ∨ j<d-2*↑a.length-1) : panel a d j=false := by
  simp only [panel]
  split
  · rfl
  rw [bit,List.getElem?_eq_none (by omega)]
  rfl

theorem panel.raw (a : Word) (d : Int) (i : Nat) :
    panel a d (d-2*↑(i+1:Nat))=bit a i ∧
    panel a d (d-2*↑(i+1:Nat)-1)=(bit a i && decide ((i+1)%2=0)) := by
  simp only [panel,show (d-(d-2*↑(i+1:Nat))).toNat=2*(i+1) by omega,
    show (d-(d-2*↑(i+1:Nat)-1)).toNat=2*(i+1)+1 by omega,
    show 2*(i+1)/2=i+1 by omega,show (2*(i+1)+1)/2=i+1 by omega,
    show (2*(i+1))%2=0 by omega,show (2*(i+1)+1)%2=1 by omega]
  simp

theorem bit.all_low (z : zero a=true) (i : Nat) : bit a i=false := by
  induction a generalizing i with
  | nil => simp [bit]
  | cons v a ih =>
    simp [zero] at z
    cases i with
    | zero => simp [bit,z.1]
    | succ i => exact ih (by simp [zero,z.2]) _

theorem panel.blank (z : zero a=true) (d j : Int) : panel a d j=false := by
  simp [panel,bit.all_low z]

theorem bit.first (z : zero a=false) :
    ∃ i<a.length, bit a i=true ∧ ∀ j<i, bit a j=false := by
  induction a with
  | nil => contradiction
  | cons v a ih =>
    cases v with
    | true => exact ⟨0,by simp,rfl,fun _ h => False.elim (by omega)⟩
    | false =>
      obtain ⟨i,u,v,l⟩ := ih z
      refine ⟨i+1,by simpa using u,v,?_⟩
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact l j (by omega)

/-- Any nonzero word suppresses the signal through the pair of
output rays. This holds independently of all lower data and of
the row beyond the pulse. -/
theorem suppress (z : zero a=false) (pos : w+2*↑(latency a)=d)
    (src : x d=true) (same : ∀ i<d, x i=y i)
    (load : ∀ i≥w+2, y i=panel a d i) :
    ∀ i≤w+1, frame x (latency a) i=frame y (latency a) i := by
  obtain ⟨i,u,v,l⟩ := bit.first z
  have f := panel.raw a d i
  unfold latency at pos ⊢
  apply mask (t:=i+1) (j:=d-2*↑(i+1:Nat)) (by omega) (by omega) (by omega) pos src same
  · rw [load _ (by omega),f.1,v]
  · rw [load _ (by omega),f.2,v,Bool.true_and]
  intro j hj
  rw [load _ (by omega)]
  simp only [panel]
  split
  · rfl
  rw [l _ (by omega)]
  rfl

/-- A clear panel and source give the pair 11 at the output. -/
theorem transmit (a : Word) (pos : w+2*↑(latency a)=d) (src : x d=true)
    (gap : ∀ i, w≤i → i<d → x i=false) :
    frame x (latency a) w=true ∧ frame x (latency a) (w+1)=true := by
  have p : 0<latency a := by unfold latency;omega
  have q := arrive p pos src (fun i l => gap i (by omega))
  rw [gap w (by omega) (by omega)] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Pulse
