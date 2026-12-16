import Rule30.BobbinWeft

/-! The three sweeps repeat indefinitely on the actual raw queue. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
set_option Elab.async false

def start (j n : Nat) : Nat → Nat
  | 0 => j
  | r+1 => start j n r+3*width n r

def ArrayAt (x : Word) (j : Nat) (v : Word) :=
  phase j=4 ∧ line source x j=bank X 0 v

def atSweep (j n r s : Nat) := start j n r+s*width n r

variable {x v : Word} {j k : Nat}

theorem repeats (h : ArrayAt x j v) (r : Nat) :
    phase (start j v.length r)=4 ∧ line source x (start j v.length r)=bank X r v := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have a := sweep (m:=X) rfl ih.1 ih.2 (transform v r letters.2.1)
    have b := phase4 _ r v.length ih.1
    have c := sweep (m:=P) rfl b a (transform v r letters.2.2.1)
    have d := phase4 _ r v.length b
    have e := sweep (m:=Z) rfl d c (expand v r)
    rw [start,show ∀a b : Nat,a+3*b=a+b+b+b by intros;omega]
    exact ⟨phase4 _ r v.length d,e⟩

theorem stages (h : ArrayAt x j v) (r : Nat) :
    let t := atSweep j v.length r
    (phase (t 0)=4 ∧ line source x (t 0)=bank X r v) ∧
    (phase (t 1)=4 ∧ line source x (t 1)=bank P r v) ∧
    (phase (t 2)=4 ∧ line source x (t 2)=bank Z r v) := by
  have g := repeats h r
  have a := sweep (m:=X) rfl g.1 g.2 (transform v r letters.2.1)
  have b := phase4 _ r v.length g.1
  have c := sweep (m:=P) rfl b a (transform v r letters.2.2.1)
  simp only [atSweep,Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.two_mul,←Nat.add_assoc]
  exact ⟨g,⟨b,a⟩,phase4 _ r v.length b,c⟩

theorem wide (v : Word) (h : v≠[]) (r : Nat) : r<width v.length r := by
  have := Nat.le_mul_of_pos_right (block r) (List.length_pos_iff.mpr h)
  unfold width block at *
  omega

theorem late (j r : Nat) (v : Word) (h : v≠[]) : j+r≤start j v.length r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => rw [start];have := wide v h r;omega

theorem stays (h : ArrayAt x j v) (e : v≠[]) (t : Nat) : line source x t≠[] := by
  intro z
  have p := late j t v e
  have b := Bobbin.blank x t (start j v.length t-t) z
  rw [Nat.add_sub_of_le (by omega),(repeats h t).2] at b
  have w := length (m:=X) rfl t v
  rw [b,List.length_nil] at w
  have := wide v e t
  omega

theorem grows (h : ArrayAt x j v) (e : v≠[]) (t : Nat) :
    ∃ d,t<d ∧ t<(line source x d).length := by
  refine ⟨start j v.length (t+1),by have := late j (t+1) v e;omega,?_⟩
  rw [(repeats h (t+1)).2,length (m:=X) rfl]
  have := wide v e (t+1)
  omega

end Rule30.ForwardLoom.Bobbin.Weft
