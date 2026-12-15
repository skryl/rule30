import Rule30.DoublePortSigned

/-!
A finite word in ordinary left-to-right order, ending with the
rightmost one, suffices for exact signed readout. Leading zeros
are allowed. The length is part of this input, and matters:
no terminating observation of individual moving rays can serve
as an exact zero test on this family without an extent bound.
-/
namespace Rule30.Double.Depth.Signed
open Ruler
open Transit.Stride (Repeat)
open Mask (Table)

/-- The 30-ray header is at the right end. -/
def expand (w : List Bool) : Row := fun i =>
  let n := w.length-30
  if i< -(↑n:Int) then false else w[(i+↑n).toNat]?.getD false

def patch (x : Row) (n : Nat) := List.ofFn fun j : Fin (n+30) => x (↑j.val-↑n)

def live (w : List Bool) := decode (expand w) (w.length-30)
def flags (w : List Bool) := (live w).2.tag

theorem complete {w : List Bool} : Covers (expand w) (w.length-30) := by
  intro i l
  rw [expand,if_pos l]

theorem restores {x : Row} {n : Nat} (l : Covers x n) (u : ∀ j>(29:Int), x j=false) :
    expand (patch x n)=x := by
  funext i
  have len : (patch x n).length=n+30 := List.length_ofFn
  rw [expand,len,Nat.add_sub_cancel]
  split
  · exact (l i ‹_›).symm
  by_cases h : i≤29
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [patch,List.getElem_ofFn,Option.getD_some,show (↑(i+↑n).toNat:Int)-↑n=i by omega]
  rw [List.getElem?_eq_none (by omega),u i (by omega)]
  rfl

variable (m : Table) (s : State) (q : Nat)

def output :=
  patch (frame (install m s) (64*q)) (budget (bits m s).length+128*(back m s+q))

theorem output_row :
    expand (output m s q)=frame (install m s) (64*q) :=
  restores (extent m s q) (right m s q)

/-- The numeric decoder receives the current finite word only.
Its proof applies equally to tight patches and overestimates. -/
theorem recovered {w : List Bool} (h : expand w=frame (install m s) (64*q)) :
    live w=(m,Mask.atTime m s q) := by
  rw [live,h]
  exact recover m s q (by rw [← h];exact complete)

theorem reports {w : List Bool} (h : expand w=frame (install m s) (64*q)) :
    let u := Mask.atTime m s q
    (flags w%2=1 ↔ u.b=0) ∧ (2≤flags w ↔ u.c=0) ∧
    (flags w=3 ↔ u.b=0 ∧ u.c=0) := by
  rw [flags,recovered m s q h]
  exact ⟨State.tag_b _,State.tag_c _,State.tag_three _⟩

/-- Every bounded moving observation recurs, even one that includes
an arbitrarily large, input-dependent number of lower cells. -/
theorem returns (j : Int) :
    ∃ n : Nat, 0<n ∧ ∀ i≥j, frame (install m s) (64*(64*n)) i=install m s i := by
  have h := launches m s 0
  rw [Nat.mul_zero,origin,Int.natCast_zero,Mask.atTime_zero] at h
  have rep : Repeat (install m s) 4096 0 := by
    intro i l
    have e := h.after 4096 i.toNat
    rw [Wide.code_period,← h,Int.toNat_of_nonneg l,Int.zero_add] at e
    exact e
  let k := (-j).toNat
  refine ⟨4^k,Nat.pow_pos (by decide),?_⟩
  rw [← Nat.mul_assoc,show 64*64=4096 by decide,Nat.mul_comm]
  exact fun i l => rep.stride (by decide) k i (by unfold k;omega)

/-- Finite adaptive sampling has this locality property at any
particular accepting input, since the sampled sites are bounded
below. The statement even allows arbitrary access above the bound. -/
def localAt (f : Row → Bool) (x : Row) :=
  ∃ j : Int, ∀ y : Row, (∀ i≥j, y i=x i) → f y=f x

theorem no_local_joint (f : Row → Bool) (finite : localAt f (install m (start 0))) :
    ¬ ∀ n : Nat, f (frame (install m (start 0)) (64*n))=true ↔
      (Mask.atTime m (start 0) n).tag=3 := by
  intro all
  obtain ⟨j,g⟩ := finite
  obtain ⟨n,pos,same⟩ := returns m (start 0) j
  have a := (all 0).mpr rfl
  rw [Nat.mul_zero,origin] at a
  have e := (all (64*n)).mp ((g _ same).trans a)
  have z := (State.tag_three _).mp e
  rw [show (↑(64*n:Nat):Int)=32*(2*↑n) by omega,Mask.atTime_block] at z
  simp only [start] at z
  omega

end Rule30.Double.Depth.Signed
