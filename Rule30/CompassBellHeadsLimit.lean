import Rule30.CompassBellHeadsPair

/-!
The exact single-bit transfer has one input address x and one clock
H. Its outputs are x+a and 64H for a fixed a<63H. There are only
65² possible grid points in that box. Two monotone clocks with a
finite table cannot do this for all x from 1 through H at two large
scales H and 4096H. A third clock suffices by transferred.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Heads.Two
open Plan (Target)
open Duet (slot)

variable {n p h a b : Nat} {m : Machine n p} {s : Fin n}

private theorem collide (k : Nat) (f : Fin (k+1) → Fin k) :
    ∃ i j, i≠j ∧ f i=f j := by
  induction k with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    let last : Fin (k+1+1) := ⟨k+1,by omega⟩
    let g (i : Fin (k+1)) : Fin (k+1+1) := ⟨i.val,by omega⟩
    by_cases hit : ∃ i, f (g i)=f last
    · obtain ⟨i,e⟩ := hit
      exact ⟨g i,last,by intro he;have hc : i.val=k+1 := congrArg (Fin.val (n:=k+1+1)) he;omega,e⟩
    have ne (i : Fin (k+1)) : (f (g i)).val≠(f last).val :=
      fun z => hit ⟨i,Fin.ext z⟩
    let drop (i : Fin (k+1)) : Fin k :=
      ⟨if (f (g i)).val<(f last).val then (f (g i)).val else (f (g i)).val-1,
        by have := ne i;split <;> omega⟩
    obtain ⟨i,j,v,e⟩ := ih drop
    refine ⟨g i,g j,fun q => v (Fin.ext (congrArg (Fin.val (n:=k+1+1)) q)),?_⟩
    have w := congrArg Fin.val e
    simp only [drop] at w
    have l := ne i
    have r := ne j
    apply Fin.ext
    split at w <;> split at w <;> omega

def Request (m : Machine n p) (s : Fin n) (h a : Nat) :=
  ∀ x, 0<x → x≤h → ∃ e, Ends m ⟨s,x,h⟩ e ∧ e.main=x+a ∧ e.aux=h*64

private def entries (n : Nat) := 4225*n

private def encode (h : Nat) (r : Point n) :=
  4225*r.state.val+65*(r.main/h)+r.aux/h

private theorem fit {r : Point n} (x : r.main≤h*64) (y : r.aux≤h*64) :
    encode h r<entries n := by
  have l := Nat.div_le_of_le_mul x
  have u := Nat.div_le_of_le_mul y
  rw [encode,entries]
  omega

private theorem inject {r t : Point n} (g : joint h r) (k : joint h t)
    (x : r.main≤h*64) (y : r.aux≤h*64) (v : t.main≤h*64) (w : t.aux≤h*64)
    (e : encode h r=encode h t) : r=t := by
  have xl := Nat.div_le_of_le_mul x
  have yl := Nat.div_le_of_le_mul y
  have vl := Nat.div_le_of_le_mul v
  have wl := Nat.div_le_of_le_mul w
  have x0 := Nat.zero_le (r.main/h)
  have y0 := Nat.zero_le (r.aux/h)
  have v0 := Nat.zero_le (t.main/h)
  have w0 := Nat.zero_le (t.aux/h)
  rw [encode,encode] at e
  have a : r.state=t.state := Fin.ext (by omega)
  have b : r.main=t.main := by
    rw [←Nat.div_mul_cancel g.1,←Nat.div_mul_cancel k.1]
    exact congrArg (·*h) (by omega)
  have c : r.aux=t.aux := by
    rw [←Nat.div_mul_cancel g.2,←Nat.div_mul_cancel k.2]
    exact congrArg (·*h) (by omega)
  cases r;cases t;simp_all

theorem obstruction {j : Nat} (big : 4225*n<2^j) (fast : a<2^j*63)
    (period : p∣2^j*4095) :
    ¬(Request m s (2^j) a ∧ Request m s (2^j*4096) b) := by
  rintro ⟨one,two⟩
  have pos : 0<2^j := Nat.two_pow_pos _
  have points (i : Fin (entries n+1)) :
      ∃ r, joint (2^j) r ∧ r.main≤2^j*64 ∧ r.aux≤2^j*64 ∧
        ∃ e, Ends m r e ∧ e.main=i.val+1+a := by
    have small : i.val+1≤2^j := by have := i.isLt;unfold entries at this;omega
    obtain ⟨e,g,u,v⟩ := one (i.val+1) (by omega) small
    obtain ⟨f,t,_,w⟩ := two (i.val+1) (by omega) (by omega)
    have y : Ends m (shift (2^j*4095) ⟨s,i.val+1,2^j⟩) f := by
      simp only [shift,show 2^j+2^j*4095=2^j*4096 by omega]
      exact t
    obtain ⟨r,c,l⟩ := meet (Nat.dvd_mul_right _ _) period g
      (Nat.succ_pos _) pos y (by omega)
    have d := l.bounds
    exact ⟨r,c,by omega,by omega,e,l,u⟩
  let r (i : Fin (entries n+1)) := Classical.choose (points i)
  have track (i) := Classical.choose_spec (points i)
  let map (i : Fin (entries n+1)) : Fin (entries n) :=
    ⟨encode (2^j) (r i),fit (track i).2.1 (track i).2.2.1⟩
  obtain ⟨i,j',diff,same⟩ := collide _ map
  obtain ⟨g,u,v,e,h,l⟩ := track i
  obtain ⟨k,x,y,f,t,w⟩ := track j'
  have eq := inject g k u v x y (congrArg Fin.val same)
  rw [eq] at h
  have := congrArg Point.main (h.unique t)
  exact diff (Fin.ext (by omega))

theorem writeLimit (p : Target) (z k : Nat) (l : 0<k) (fresh bit : Bool)
    (m : Machine n 13) (s : Fin n) (big : 4225*n<edge z k) :
    ¬(Request m s (edge z k) (gain p z k fresh [bit]) ∧
       Request m s (edge z (k+2)) (gain p z (k+2) fresh [bit])) := by
  have e : edge z (k+2)=edge z k*4096 := by
    rw [increase,increase]
    omega
  rw [e]
  have fast := (rates p z k l fresh bit).2
  have g : edge z k=2^(6*k+Duet.height z) := (Nat.pow_add ..).symm
  rw [g] at fast big ⊢
  exact obstruction big fast (Nat.dvd_mul_left_of_dvd (by decide : 13∣4095) _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Heads.Two
