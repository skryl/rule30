import Rule30.TwoSixLogCheck

/-!
One Boolean procedure on one current finite support. The input
word, program, number of completed instructions and elapsed time
are not arguments. This external reader may use an unbounded
region and extensive computation to validate the root.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board Calibrated)

def compare (a b : Board) :=
  decide (a.width=b.width) &&
    (List.range (a.width+1)).all (fun i => decide (a.row (14-↑i)=b.row (14-↑i)))

def checkRoot {m : Nat} (s : Board) (p : Table m) (a : Entry m) :=
  let u := setup (table p) (raw a)
  compare (u.after ((s.width-u.width)/2)) s

def checkFor {m : Nat} (s : Board) (p : Table m) :=
  let w := payload s (Ray.ROM.length m)
  match audit p w w.length with
  | none => false
  | some (a,b) => decide (p b.1=Instr.halt) && checkRoot s p a

def check (s : Board) := checkFor s (Ray.ROM.decode s.read (arity s))

theorem compare_iff (a b : Board) : compare a b=true ↔ Match a b := by
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,Match]

theorem checkRoot_iff {m : Nat} (s : Board) (p : Table m) (a : Entry m) :
    checkRoot s p a=true ↔ root s p a := compare_iff _ _

theorem checkFor_iff {m : Nat} (s : Board) (p : Table m) :
    checkFor s p=true ↔ ∃ a, valid a ∧ root s p a ∧ claim p a s := by
  constructor
  · rw [checkFor]
    split
    · intro h;contradiction
    next a b e =>
      rw [Bool.and_eq_true,decide_eq_true_eq,checkRoot_iff]
      have z := audit_iff.mp e
      exact fun h => ⟨a,z.1,h.2,b,z.2,h.1⟩
  rintro ⟨a,g,h,b,c,l⟩
  have u := audit_iff.mpr ⟨g,c⟩
  simp only [checkFor,u,Bool.and_eq_true,decide_eq_true_eq,checkRoot_iff]
  exact ⟨l,h⟩

theorem check_iff (s : Board) : check s=true ↔ accepts s := by
  rw [check]
  constructor
  · intro a
    obtain ⟨z,g,h,k⟩ := (checkFor_iff _ _).mp a
    exact ⟨_,_,z,rfl,rfl,g,h,k⟩
  rintro ⟨m,p,z,rfl,rfl,g,h,k⟩
  exact (checkFor_iff _ _).mpr ⟨z,g,h,k⟩

def strip (s : Board) := List.ofFn (fun j : Fin (s.width+1) => s.row (14-↑j.val))
def unpack (v : List Bool) : Board :=
  ⟨fun j => if j>14 then false else v[(14-j).toNat]?.getD false,v.length-1⟩
def observe (v : List Bool) := check (unpack v)

theorem unpack_strip {s : Board} (h : Calibrated s) : unpack (strip s)=s := by
  have w : (strip s).length=s.width+1 := List.length_ofFn
  have r : (unpack (strip s)).row=s.row := by
    funext j
    by_cases a : 14<j
    · simp [unpack,a,h.empty _ a]
    by_cases b : 14-↑s.width≤j
    · have e : (14-j).toNat<(strip s).length := by omega
      simp only [unpack,if_neg a,List.getElem?_eq_getElem e,Option.getD_some]
      simp only [strip,List.getElem_ofFn,show (14:Int)-↑(14-j).toNat=j by omega]
    obtain ⟨k,l,g⟩ := h.endAt
    simp only [unpack,if_neg a,List.getElem?_eq_none (by omega : (strip s).length≤(14-j).toNat),
      Option.getD_none,g.2 _ (by omega : j<k)]
  cases s
  simp only [unpack,Board.mk.injEq,w,Nat.add_sub_cancel,and_true]
  exact r

theorem observed {m : Nat} (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t, observe (strip ((install p c).after t))=true := by
  rw [verified]
  apply exists_congr
  intro t
  have h := (calibration_at (initial p c)).after t
  rw [observe,unpack_strip h,check_iff]

end Rule30.Two.Six.Log
