import Rule30.DoubleRelayBobbinTrackLatchBody
import Rule30.DoubleRelayBobbinTrackLatchRim
import Rule30.DoubleRelayBobbinTrackLatchProof
import Rule30.DoubleRelayBobbinTrackLatchTail

/-! Combine the actual controller sweep with the leading frame. Live
commands return to a legal representation. A halting command instead
writes a finite string of zeros, including the new leading bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
    {w : List α} {t : Word} {l : Lane} {v y : List (Sym α)}

def framed (u : Word) (v : List (Sym α)) := panel a c u ++ body a c v
def input (w : List α) := framed a c [] (mark true w ++ [.last])
def Represents (w : List α) (t : Word) :=
  ∃u v,Packed true w v ∧ t=framed a c u v

theorem represents (hw : w≠[]) : Represents a c w (input a c w) := ⟨_,_,initial hw,rfl⟩

theorem active (r : Represents a c w t) : w≠[] := by
  obtain ⟨_,_,p,_⟩ := r
  exact p.active

theorem framed_length (u : Word) (v : List (Sym α)) (l : Lane) :
    2*l.stride (enlarge a).B≤(framed a c u v).length := by
  have cap : 1≤(enlarge a).capacity c := (enlarge a).capacity_pos c
  have d : 16*(enlarge a).B≤(enlarge a).size c :=
    Nat.le_mul_of_pos_right _ cap
  rw [framed,panel,List.length_append,List.length_append,head_length_bank,bank_length]
  have e : l.stride (enlarge a).B≤16*(enlarge a).B := by
    cases l <;> simp only [Lane.stride] <;> omega
  omega

theorem input_nonempty (w : List α) : input a c w≠[] := by
  apply List.ne_nil_of_length_pos
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Lane.even.positive (enlarge a).base))
    (framed_length a c _ _ .even)

theorem entry_inlet (w : List α) : inlet (entry c w) := by
  cases k : kind c w <;> cases y : w.any c.flag <;> simp [entry,k,y,inlet]

theorem end_offset (u : Word) (r : Trace c ((enlarge a).extra c) l v y) :
    (l.offset (enlarge a).B+l.stride (enlarge a).B-
      (framed a c u v).length%l.stride (enlarge a).B)%l.stride (enlarge a).B=
      l.stride (enlarge a).B/4 := by
  rw [framed,List.length_append,body_length,Nat.add_mod (panel a c u).length,
    Nat.mod_eq_zero_of_dvd (panel_dvd a c l u),Nat.zero_add,Nat.mod_mod]
  exact (enlarge a).end_offset c r

theorem live_step (u : Word) (i : inlet l) (e : live l=true)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃z,[false] ++ (view a l (framed a c u v)).flatMap (emit (bank a c))=framed a c z y := by
  obtain ⟨z,h⟩ := panel_expand a c u i e
  refine ⟨z,?_⟩
  rw [framed,view_append a _ _ (panel_dvd a c l u),List.flatMap_append,
    ←List.append_assoc,h,body_expand a c r e]
  rfl

theorem stop_step (u : Word) (i : inlet l) (e : live l=false)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃n,(view a l (framed a c u v)).flatMap (emit (bank a c))=Z n := by
  obtain ⟨k,h⟩ := panel_erase a c u i e
  obtain ⟨n,g⟩ := body_erase a c r e
  rw [framed,view_append a _ _ (panel_dvd a c l u),h,g,←Z_add,Alphabet.zero_emit]
  exact ⟨_,rfl⟩

theorem simulation (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) :
    Simulation c (strip a c) (Represents a c) := by
  refine ⟨fun _ _ r => active a c r,?_⟩
  intro w t hw rel
  obtain ⟨u,v,p,rfl⟩ := rel
  obtain ⟨y,r,n⟩ := trace c ((enlarge a).extra c) ne hw p
  obtain ⟨h,d,o⟩ := entry_case (enlarge a) c w
  have f := end_offset a c u r
  rw [d,o] at f
  have b := framed_length a c u v (entry c w)
  rw [d] at b
  refine ⟨h,finish_mod f,b,?_⟩
  rw [strip_last,Select,←d,←o,←view]
  by_cases z : kind c w=.halt
  · rw [if_pos z]
    exact stop_step a c u (entry_inlet c w) (by rw [entry,z];rfl) r
  rw [if_neg z]
  obtain ⟨j,g⟩ := live_step a c u (entry_inlet c w) ((entry_live c w).mpr z) r
  exact ⟨j,y,n z,g⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
