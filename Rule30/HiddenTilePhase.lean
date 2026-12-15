import Rule30.HiddenTileApproach

/-!
Two launch labels select two phases of the same pulse. From either
phase the receiver sees the same idle pair up to contact. At contact
four rays encode the arriving bit and its complement.
-/
namespace Rule30.HiddenTile.Phase
open Ruler (frame)

def transit (n : Nat) := 68*(n+2)
def lip (d : Int) (n : Nat) := d-78*↑(n+2)
def rounds (a : Bool) (n : Nat) := if a then n else n+1
def lag (a : Bool) : Nat := if a then 17 else 0
def offset (a : Bool) : Int := if a then 26 else 0
def header (a : Bool) : Nat := if a then 3 else 12

variable {x : Row} {d : Int} {a : Bool}

theorem plan (a : Bool) (n : Nat) (d : Int) :
    transit n=delay a+68*rounds a n+lag a ∧
    lip d n+offset a=d-↑(distance a)-78*↑(rounds a n) := by
  unfold transit lag lip offset rounds delay distance
  cases a <;> simp <;> omega

theorem arrive (h : Loaded x d a) (n : Nat) :
    Ready (frame x (delay a+68*rounds a n)) (lip d n+offset a) := by
  rw [Ruler.add,(plan a n d).2]
  exact h.launched.travel _

theorem prior (h : Loaded x d a) (n : Nat) {t : Nat}
    (lt : t<delay a+68*rounds a n) (i : Int) (hi : i<lip d n+2) :
    frame x t i=lane false t (i-lip d n) := by
  have z := (plan a n d).2
  have pos : 0≤offset a := by cases a <;> decide
  have per : offset a%26=0 := by cases a <;> decide
  by_cases l : t<delay a
  · obtain ⟨f,w⟩ := h.strip t (by omega)
    obtain ⟨b,c⟩ := guard a ⟨t,l⟩
    rw [f.pair w b c i (by omega),lane,lane,
      show (i-(d-↑(distance a)))%26=(i-lip d n)%26 by omega]
  let k := (t-delay a)/68
  let u := t-delay a-68*k
  have ku : k<rounds a n ∧ u<68 ∧ delay a+(68*k+u)=t := by unfold u k;omega
  have s := (h.launched.travel k).approach (t:=u) ku.2.1 i (by omega)
  have p : delay a%17=0 := by cases a <;> decide
  rw [←Ruler.add,←Ruler.add,ku.2.2] at s
  rw [s,lane,lane,clock,clock,show u%17=t%17 by omega,
    show (i-(d-↑(distance a)-78*↑k-78))%26=(i-lip d n)%26 by omega]

set_option maxHeartbeats 10000000 in
theorem lateTable : ∀ t : Fin 27, ∀ i : Fin (stage t.val).count,
    56≤(stage t.val).width i.val ∧
    (((stage t.val).value i.val >>> 52) % (if t.val=26 then 16 else 4))=
       (if t.val=26 then 3 else clock false t.val%4) := by
  decide +kernel

theorem lateTip {j : Int} (h : Ready x j) {t : Nat} (ht : t<27) :
    Strip (frame x t) (j-26) (if t=26 then 4 else 2)
      (if t=26 then 3 else clock false t%4) := by
  obtain ⟨i,hi,w⟩ := (h.strip t (by omega)).2
  obtain ⟨l,g⟩ := lateTable ⟨t,ht⟩ ⟨i,hi⟩
  change 56≤(stage t).width i at l
  change ((stage t).value i >>> 52) % (if t=26 then 16 else 4) =
      (if t=26 then 3 else clock false t%4) at g
  have s : Strip (frame x t) (j-26) 4 ((stage t).value i >>> 52) := by
    intro k hk
    rw [Nat.testBit_shiftRight,show j-26+↑k=j-78+↑(52+k) by omega]
    exact w _ (by omega)
  split <;> rename_i e
  · simp only [if_pos e] at g ⊢
    exact s.trim (by decide) g
  · simp only [if_neg e] at g ⊢
    exact s.trim (by decide) g

theorem tip (h : Loaded x d a) (n : Nat) {u : Nat} (hu : u≤lag a+9) :
    Strip (frame x (delay a+68*rounds a n+u)) (lip d n)
      (if u=lag a+9 then 4 else 2) (if u=lag a+9 then header a else clock false u%4) := by
  rw [Ruler.add]
  cases a
  · have w := (arrive h n).tip (t:=u) (by change u≤0+9 at hu;omega)
    rw [show lip d n+offset false=lip d n by unfold offset;simp] at w
    exact w
  have w := lateTip (arrive h n) (t:=u) (by change u≤17+9 at hu;omega)
  rw [show lip d n+offset true-26=lip d n by unfold offset;simp] at w
  exact w

theorem pair (h : Loaded x d a) (n : Nat) {t : Nat} (ht : t<transit n+9)
    (i : Int) (lo : lip d n≤i) (hi : i<lip d n+2) :
    frame x t i=lane false t (i-lip d n) := by
  by_cases lt : t<delay a+68*rounds a n
  · exact prior h n lt i hi
  let u := t-(delay a+68*rounds a n)
  have z := (plan a n d).1
  have small : u<lag a+9 := by unfold u;omega
  have w := tip h n (u:=u) (by omega)
  rw [if_neg (by omega),if_neg (by omega),show delay a+68*rounds a n+u=t by unfold u;omega] at w
  have c := w (i-lip d n).toNat (by omega)
  have p : delay a%17=0 := by cases a <;> decide
  rw [show lip d n+↑(i-lip d n).toNat=i by omega] at c
  rw [c,show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,lane,clock,clock,show u%17=t%17 by unfold u;omega,
    show ((i-lip d n)%26).toNat=(i-lip d n).toNat by omega]

theorem contact (h : Loaded x d a) (n : Nat) :
    Strip (frame x (transit n+9)) (lip d n) 4 (header a) := by
  have w := tip h n (u:=lag a+9) (by omega)
  rw [if_pos rfl,if_pos rfl,←Nat.add_assoc,←(plan a n d).1] at w
  exact w

end Rule30.HiddenTile.Phase
