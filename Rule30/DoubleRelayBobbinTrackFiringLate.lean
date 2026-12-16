import Rule30.DoubleRelayBobbinTrackFiring

/-! The two substitution choices also fire on every live selection.
The projected end marker contains both bit values and supplies both
witnesses, regardless of the active cells and the preceding padding. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem late {w : Word} {k i : Nat} {b : Bool} (P : Word)
    (l : w.length%2^(k+2)=2^k)
    (h : (pick (2^(k+2)) (2^(k+1)) w)[i]?=some b) :
    Fires (Shape.launch P w) (4+b.toNat)
      (Weave.clock (machine P).compile (false,w) (k+1)+(8*(2*i+1)+b.toNat)) := by
  have d : w.length=2^k*(4*(w.length/2^(k+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters k).1,←l,Nat.div_add_mod]
  obtain ⟨u,s,_,v⟩ := half_selection P w _ _ d
  rw [pick_at_of_pos (Nat.two_pow_pos _)] at h
  have f : u[2*i+1]?=some b := by
    rw [v,show 2*(2*i+1)=4*i+2 by omega,Nat.mul_add,
      ←Nat.mul_assoc,←(quarters k).1,←Nat.pow_succ,h]
  have g := (machine P).reached (false,w) (k+1)
  rw [s] at g
  exact (Shape.first_fires P true f).shift g

variable {α : Type}

theorem Trace.ends {c : Controller α} {ex : Extra α} {l : Lane} {v t : List (Sym α)}
    (r : Trace c ex l v t) : ∃u,t=u++[Sym.last] := by
  induction r with
  | @last l _ =>
    exact ⟨.guard :: List.replicate (ex l .last) .junk,rfl⟩
  | cons _ _ ih =>
    obtain ⟨u,rfl⟩ := ih
    exact ⟨_,(List.append_assoc ..).symm⟩

namespace Alphabet
variable (a : Alphabet α) (c : Controller α)

theorem ending {l : Lane} {v t : List (Sym α)}
    (r : Trace c (a.extra c) l v t) (e : live l=true) (b : Bool) :
    ∃i : Nat,(a.scan c l v)[i]?=some b := by
  obtain ⟨u,rfl⟩ := r.ends
  refine ⟨(a.tape c [true] u).length+2*b.toNat,?_⟩
  rw [a.scan_live c r e,tape_append,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  cases b <;> rfl

theorem late_fires {w : List α} {v t : List (Sym α)}
    (r : Trace c (a.extra c) (entry c w) v t) (e : kind c w≠.halt) (b : Bool) :
    ∃i,Fires (a.loaded c v) (4+b.toNat) i := by
  obtain ⟨k,m,z⟩ := entry_case a c w
  obtain ⟨u,h⟩ := a.ending c r ((entry_live c w).mpr e) b
  have f := a.end_offset c r
  rw [m,z] at f
  rw [scan,m,z] at h
  exact ⟨_,late _ (finish_mod f) h⟩

theorem all_fire {w : List α} {v t : List (Sym α)}
    (r : Trace c (a.extra c) (entry c w) v t) (e : kind c w≠.halt)
    (j : Nat) (g : j<8) : ∃i,Fires (a.loaded c v) j i := by
  by_cases f : j=4
  · subst j;exact a.late_fires c r e false
  by_cases d : j=5
  · subst j;exact a.late_fires c r e true
  have h : v≠[] := by cases r <;> simp
  exact Shape.early (a.program c) (a.raw_both c h) j g f d

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
