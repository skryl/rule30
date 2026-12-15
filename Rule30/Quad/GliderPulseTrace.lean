import Rule30.Quad.GliderPulseCone

/-! Local certification of a pulse followed by its answer. The checks
only concern the incoming marker and the next fixed 11 probe. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler Plan.Packed

def shows (x : Row) (t : Nat) (q : Bool) :=
  signal x t ∧ run x (t+12) (-1757)=q

def between (x : Row) (s t : Nat) := ∀ u,s≤u → u<t → ¬signal x u
def first (x : Row) (t : Nat) (q : Bool) := shows x t q ∧ between x 0 t
def reports (x : Row) := ∃ t,first x t true

def Visible (x : Row) (t : Nat) (j : Int) (a p d : Nat) :=
  ∀ k<d, (evolve a k).testBit (p-k)=frame x (t+k) (j+↑(p-k:Nat))

variable {x : Row} {j : Int} {t d u n w p a : Nat} {q : Bool}

theorem Visible.start : Visible x t j a p 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Visible.more (v : Visible x t j a p d)
    (h : Has (frame x (t+u)) j w (evolve a u)) (l : u≤d)
    (r : p+n≤2*u+w) (z : n≤p+1) : Visible x t j a p n := by
  intro k g
  by_cases b : k<d
  · exact v k b
  have s := after h (k-u) (m:=p-k+1) (by omega) (p-k) (by omega)
  rwa [←add,←Tally.evolve_add,Nat.add_sub_of_le (by omega : u≤k),
    show t+u+(k-u)=t+k by omega] at s

theorem Visible.site (v : Visible x t j a p d)
    (l : j+↑p+↑t= -1757) (z : d≤p+1) (i : Nat) (b : i<d) :
    (samples a p d).testBit i=run x (t+i) (-1757) := by
  rw [sample _ _ _ _ b,v _ b,frame]
  congr 1
  omega

def check (a p d : Nat) (q : Bool) :=
  let bits := samples a p (d+13)
  positions d bits 12=0 ∧ (∀ i : Fin 12,bits.testBit (d+i.val)=(1521:Nat).testBit i.val) ∧
    bits.testBit (d+12)=q

instance (a p d : Nat) (q : Bool) : Decidable (check a p d q) := by unfold check;infer_instance

theorem Visible.read (v : Visible x t j a p (d+13))
    (l : j+↑p+↑t= -1757) (z : d+13≤p+1) (b : check a p d q) :
    shows x (t+d) q ∧ between x t (t+d) := by
  have s := v.site l z
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [Nat.add_assoc,←s _ (by omega)]
    exact b.2.1 i
  · rw [Nat.add_assoc,←s _ (by omega)]
    exact b.2.2
  intro u lo hi f
  have r : (positions d (samples a p (d+13)) 12).testBit (u-t)=true := by
    apply kept (by omega)
    intro i li
    rw [s _ (by omega),show t+(i+(u-t))=u+i by omega]
    exact f ⟨i,li⟩
  rw [b.1] at r
  simp at r

def probe : Tally.Card := .probe true true
def raw := (Tally.entry probe false).raw

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem early : check raw 2029 1640 false := by decide +kernel
theorem late : check raw 1983 1775 true := by decide +kernel

end Rule30.Quad.Glider.Pulse
