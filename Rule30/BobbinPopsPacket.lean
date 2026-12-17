import Rule30.BobbinPopsGrowth

/-! Test a finite reader that can emit a different number of residues at each return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

abbrev Packets := Nat → Tape

def count (y : Packets) : Nat → Nat
  | 0 => 0
  | k+1 => count y k+(y k).length

def Matches (y : Packets) (s : State) (h : Nat) :=
  (∃ k,h≤count y k) ∧
    ∀ k r,r<(y k).length → count y k+r<h →
      head s (count y k+r)=(y k)[r]?

def Aligned (y : Packets) (i j : Nat) := ∀ k,y (i+k)=y (j+k)

variable {y : Packets} {B : Nat}

theorem count.mono (y : Packets) (l : i≤j) : count y i≤count y j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [Nat.add_succ,count];omega

theorem count.bound (b : ∀ k,(y k).length≤B) (j : Nat) : count y j≤j*B := by
  induction j with
  | zero => rw [count,Nat.zero_mul];exact Nat.le_refl _
  | succ j ih =>
    rw [count,Nat.succ_mul]
    have := b j
    omega

theorem count.cross (l : i≤j) (a : count y i≤m) (b : m<count y j) :
    ∃ k r,m=count y (i+k)+r ∧ r<(y (i+k)).length := by
  induction j with
  | zero =>
    rw [count] at b
    omega
  | succ j ih =>
    by_cases u : m<count y j
    · exact ih (by
        by_cases z : i=j+1
        · rw [z] at a; omega
        omega) u
    have d : i≤j := by
      by_cases z : i=j+1
      · rw [z] at a; omega
      omega
    rw [count] at b
    exact ⟨j-i,m-count y j,by rw [Nat.add_sub_of_le d];omega,
      by rw [Nat.add_sub_of_le d];omega⟩

theorem Aligned.offsets (e : Aligned y i j) (v : Nat) : count y (i+v)+count y j=count y (j+v)+count y i := by
  induction v with
  | zero => rw [Nat.add_zero,Nat.add_zero,Nat.add_comm]
  | succ v ih =>
      rw [Nat.add_succ,Nat.add_succ,count,count,e]
      omega

theorem Aligned.cross (e : Aligned y i j) (a : i<j)
    (d : Matches y s h) (u : count y j+m<h) :
    head s (count y i+m)=head s (count y j+m) := by
  obtain ⟨k,l⟩ := d.1
  have c : j≤k := by
    by_cases b : k≤j
    · have := count.mono y b;omega
    omega
  obtain ⟨v,r,z,b⟩ := count.cross (y:=y) c (m:=count y j+m) (by omega) (by omega)
  have x := e.offsets v
  have p : count y i+m=count y (i+v)+r := by omega
  have h' := d.2 (j+v) r b (by omega)
  have q := count.mono y (Nat.le_of_lt a)
  rw [p,z,h',d.2 (i+v) r (by rw [e];exact b) (by omega),e v]

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
