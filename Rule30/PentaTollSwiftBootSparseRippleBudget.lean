import Rule30.PentaTollSwiftBootSparseRipple
import Rule30.PentaTollSwiftBootSoloRippleControl

/-! The measured high and low controls certify the exact minimum
number of additional eastern highs for the four-pair transfer.
Their disagreement also gives a lower bound on the candidate's
adaptive eastern radius. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Binary
open Solo.Bounce.Pulse Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def target := Total.pack 1 0
def admitted (n k : Nat) := (tree target).examine n k 0 []=true

theorem start : target.headD false=false := by decide +kernel

theorem off : install target []=Total.offRow := by
  funext i
  rw [install,start,Total.offRow,Ripple.row,Ripple.row,Ripple.make,Ripple.make]
  simp only [patch,List.not_mem_nil,decide_false,blank]

theorem on : install target [22]=Total.onRow := by
  funext i
  rw [install,start,Total.onRow,Ripple.row,Ripple.row,Ripple.make,Ripple.make]
  split
  · rfl
  split
  · rfl
  simp only [patch,List.mem_singleton,Total.pin]
  exact decide_eq_decide.mpr (by omega)

theorem possible (n k : Nat) : admitted n k ↔
    ∃s : List Nat,s.length≤k ∧ check target s n := by
  rw [admitted,Tree.Model.root]
  change (∃s : List Nat,s.length≤k ∧ pass target s n=true) ↔ _
  simp only [verified]

theorem empty (g : Total.control) (n : Nat) : admitted n 0 ↔ n≤3 := by
  rw [possible]
  constructor
  · rintro ⟨s,l,h⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : s.length=0)] at h
    by_cases f : n≤3
    · exact f
    have bad := down target _ 4 n (by omega) h
    rw [check,off] at bad
    exact False.elim (g.stops.2 bad)
  intro f
  refine ⟨[],Nat.zero_le _,down target _ n 3 f ?_⟩
  rw [check,off]
  exact g.stops.1

theorem minimum (h : Total.test) (g : Total.control) (k : Nat) : admitted 4 k ↔ 1≤k := by
  cases k with
  | zero => rw [empty g];omega
  | succ k =>
    refine iff_of_true ((possible _ _).mpr ⟨[22],?_,?_⟩) (by omega)
    · simp
    rw [check,on]
    exact h.valid

theorem forced {s : List Nat} (g : Total.control) (h : check target s 4) :
    ∃i,i∈s ∧ i<cut target 4 [] := by
  apply Classical.byContradiction
  intro f
  have e : check target [] 4 := (adapt target (u:=[]) (v:=s) (n:=4) (by
    intro i l
    exact iff_of_false (List.not_mem_nil) (fun a=>f ⟨i,a,l⟩))).mpr h
  rw [check,off] at e
  exact g.stops.2 e

theorem bounds (h : Total.test) (g : Total.control) :
    22<cut target 4 [] ∧ cut target 4 []≤486628 := by
  have e : check target [22] 4 := by rw [check,on];exact h.valid
  obtain ⟨i,f,l⟩ := forced g e
  rw [List.mem_singleton.mp f] at l
  exact ⟨l,limit target 4 []⟩

theorem endOfRun (h : Total.test) (e : Ripple.slot Total.onRow 8=true) :
    ¬check target [22] 5 := by
  rw [check,on,show 5=4+1 by decide,(Ripple.compose _ _ 4 1).2.2]
  rintro ⟨_,f⟩
  have d : Ripple.pending Total.onRow (Ripple.code target) 4=Ripple.code [false,false,true] :=
    h.transfer.2.2.2.1
  rw [d,stepV] at f
  have c : state Total.onRow 4 4=false := (List.cons.inj f.1).1.symm
  have m : Ripple.slot Total.onRow 8=false := c
  exact Bool.false_ne_true (m.symm.trans e)

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Binary
