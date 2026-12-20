import Rule30.TrackSpoolDuoPathPrefix

/-! Every high in the first bank's binary image has a specific
raw site in an active mask. The position is reconstructed only
for the causal test. The observer itself takes no prefix trace. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q)
open Quad.Cut (Changed)
set_option Elab.async false
set_option maxHeartbeats 70000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

def pixel (l : Tape n) (t : Sym (Cell n)) (j : Nat) :=
  Strike.spot (Twin.symbols n) (radius p q) (gateAt p q g) zero l t (j+1)

def HighAt (v : Tape n) (i r : Nat) :=
  ∃l t u j,v=l++t::u ∧ i=(prefixWord p q g l).length+j ∧
    (mask₁ p q g (scan (gateAt p q g) zero l) t)[j]?=some true ∧ r=pixel p q g l t j

theorem origin (d : Q) (v : Tape n) {i : Nat}
    (h : (output (gateAt p q g) (mask₁ p q g) d v)[i]?=some true) :
    ∃l t u j,v=l++t::u ∧ i=(output (gateAt p q g) (mask₁ p q g) d l).length+j ∧
      (mask₁ p q g (scan (gateAt p q g) d l) t)[j]?=some true := by
  induction v generalizing d i with
  | nil => contradiction
  | cons t v ih =>
    rw [output] at h
    by_cases e : i<(mask₁ p q g d t).length
    · rw [List.getElem?_append_left e] at h
      exact ⟨[],t,v,i,rfl,Nat.zero_add i |>.symm,h⟩
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨l,b,w,j,k,f,r⟩ := ih _ h
    refine ⟨t::l,b,w,j,by rw [k];rfl,?_,r⟩
    rw [output,List.length_append]
    omega

variable {p q g} {x : Row} {z : Int} {l v : Tape n} {i r : Nat}

theorem found (h : (prefixWord p q g l)[i]?=some true) :
    ∃r,HighAt p q g l i r := by
  obtain ⟨u,t,a,j,e,f,k⟩ := origin p q g zero l h
  exact ⟨_,u,t,a,j,e,f,k,rfl⟩

theorem lit (d : Ready p q x z (l++v)) (b : HighAt p q g l i r) :
    let w := l++v
    let k := (header p q g w).length+r
    let t := date p q w.length 1+1
    run x t (z-↑k+↑t)=true ∧
    Changed true zero (record p q g l) r (scan (gateAt p q g) zero l) ∧
    r<(record p q g l).length := by
  obtain ⟨a,t,b,j,e,_,f,rfl⟩ := b
  have h : j+1<radius p q :=
    Nat.lt_of_le_of_lt (List.getElem?_eq_some_iff.mp f).choose
      (fits₁ p q g (scan (gateAt p q g) zero a) t)
  have live := d.live 1 g
  rw [anchor p q g] at live
  have h₀ : record p q g (l++v)=record p q g l++record p q g v := by
    rw [record,strip,List.flatMap_append];rfl
  rw [h₀] at live
  have c := Quad.head (v:=record p q g v) live
  rw [show record p q g l=record p q g (a++t::b) by rw [e]] at c
  have k := Strike.visible _ _ _ _ a t b c h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Int.natCast_add,←Int.sub_sub]
    exact k
  · rw [e];exact Strike.stripHit _ _ _ _ a t b h
  rw [record,total,e]
  exact Strike.lengthAt _ _ _ _ a t b h

end Rule30.TrackSpool.Duo.Twins.Path.Hit
