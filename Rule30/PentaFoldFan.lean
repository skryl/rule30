import Rule30.PentaFoldRaw

/-! Each contact sees three possible returns and its finite initial
prefix. At most one of those sources can supply it. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

def merge (v : Fin 3 → Bool) := v 0 || v 1 || v 2

theorem someBit (v : Fin 3 → Bool) : merge v=true ↔ ∃i,v i=true := by
  simp only [merge,Bool.or_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨i,l⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [l]

variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

def branch (j w : Nat) (i : Fin 3) :=
  let m := ticks p S*j+w
  wire (arc p S s w i.val) (ideal p S s) (39*m) (endPin m)

def combine (w : Nat) (u : Bool) (v : Fin 3 → Bool) :=
  if (channel p S w).isSome then u || merge v else false

theorem branchAt (h : Covers S) (j w : Nat) (i : Fin 3) :
    branch p S s j w i=true ↔ ∃k,j=(Tern.start s).length+3*k+i.val ∧
      Rail.read (arc p S s w i.val).line (ideal p S s) k=true := by
  simp only [branch,sole (valid p S s h w i.val i.isLt),
    separate p S s h j w i.val _ i.isLt,and_comm]

theorem distinct (h : Covers S) (j w : Nat) (i i' : Fin 3)
    (u : branch p S s j w i=true) (v : branch p S s j w i'=true) :
    i=i' ∧ prefixBit p S s j w=false := by
  obtain ⟨k,f,_⟩ := (branchAt _ _ _ h _ _ _).mp u
  obtain ⟨k',f',_⟩ := (branchAt _ _ _ h _ _ _).mp v
  exact ⟨by omega,by rw [prefixBit,dif_neg (by omega)]⟩

theorem saved (h : Covers S) (j w : Nat) (a : Label Q) (e : channel p S w=some a) :
    merge (branch p S s j w)=true ↔ (Tern.start s).length≤j ∧ value p S s j w=true := by
  rw [someBit]
  constructor
  · rintro ⟨i,u⟩
    obtain ⟨k,rfl,b⟩ := (branchAt _ _ _ h _ _ i).mp u
    rw [delayed _ _ _ h _ _ _ i.isLt a e] at b
    exact ⟨by omega,b⟩
  rintro ⟨l,z⟩
  let n := j-(Tern.start s).length
  let i : Fin 3 := ⟨n%3,by omega⟩
  have f : j=(Tern.start s).length+3*(n/3)+i.val := by rw [show i.val=n%3 by rfl];unfold n;omega
  refine ⟨i,(branchAt _ _ _ h _ _ i).mpr ⟨n/3,f,?_⟩⟩
  rw [delayed _ _ _ h _ _ _ i.isLt a e,←f]
  exact z

theorem pin (h : Covers S) (j w : Nat) :
    combine p S w (prefixBit p S s j w) (branch p S s j w)=value p S s j w := by
  cases e : channel p S w with
  | none => rw [combine,value,e];rfl
  | some a =>
    have d := saved p S s h j w a e
    apply Bool.eq_iff_iff.mpr
    rw [combine,e,if_pos (by rfl),Bool.or_eq_true,d]
    by_cases l : j<(Tern.start s).length
    · rw [early _ _ _ _ _ l]
      simp [Nat.not_le_of_lt l]
    rw [prefixBit,dif_neg l]
    simp [Nat.le_of_not_gt l]

end Rule30.Penta.Slant.Difference.Input.Fold
