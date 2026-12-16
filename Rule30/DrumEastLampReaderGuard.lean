import Rule30.DrumEastLampReaderWord

/-! Soundness between stamps. At any of the thirteen possible phases,
a 45-site observation determines the next 19-site command by forward
evolution. Of the 78 predictions only six occur on a valid tape. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Recurrent (frame frame_add)
open Packet (Has evolve)
open Plan.Packed (ones)
open Two.Feedback.Control.Dense (safe)
open Roll (plain safePlain)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

def predict (m : Mode) (f : Bool) (r : Nat) :=
  crop (evolve (mark m f) (13-r)) (r+6*r/13) 19

def reserved := ([.copy,.front,.rear] : List Mode).flatMap fun m =>
  [false,true].flatMap fun f => (List.range 13).map (predict m f)

def quiet (q : Nat) := !(reserved.contains (q &&& ones 19))

theorem silent {qs : List Nat} (h : qs.all quiet=true) {k : Nat} (l : k<qs.length)
    (m : Mode) (f : Bool) {r : Nat} (v : r<13) :
    qs[k] &&& ones 19 ≠ predict m f r := by
  intro e
  have a := List.all_eq_true.mp h _ (List.getElem_mem l)
  unfold quiet at a
  rw [e] at a
  have b : reserved.contains (predict m f r)=true := by
    rw [List.contains_iff_mem]
    refine List.mem_flatMap.mpr ⟨m,?_,List.mem_flatMap.mpr ⟨f,?_,
      List.mem_map.mpr ⟨r,List.mem_range.mpr v,rfl⟩⟩⟩
    · cases m <;> simp
    cases f <;> simp
  rw [b] at a
  contradiction

def common := approach++153202::Gate.stem
def middle : Action → List Nat
  | .gate g => Gate.commands g
  | .supply c f => input c::route .copy f
  | .controlled c f => input c::route .front f
  | .parity c f => input c::route .rear f

def rest := plain 244++plain 81

theorem split (u : Action) : commands u=common++(middle u++rest) := by
  cases u <;>
    simp only [commands,common,middle,rest,offer,control,parity,left,after,finish,
      Gate.script,Gate.leg,Gate.finish,List.append_assoc,List.cons_append,List.nil_append]

theorem sizes (u : Action) : common.length=329 ∧ (middle u).length=6 := by
  refine ⟨rfl,?_⟩
  cases u with
  | gate g => exact (show ∀i,(Gate.commands i).length=6 by decide +kernel) g
  | supply c f | controlled c f | parity c f => cases f <;> rfl

theorem safeCommands (u : Action) : (commands u).all safe=true := by
  have v : safe 153202=true := List.all_eq_true.mp (safePlain 1) _ (by simp [plain])
  rw [split,common,rest,List.all_append,List.all_append,List.all_cons,List.all_append,
    List.all_append,safeApproach,v,Gate.protectedStem,safePlain,safePlain]
  have mid : (middle u).all safe=true := by
    cases u with
    | gate g => exact (Gate.checked g).1
    | supply c f | controlled c f | parity c f =>
      rw [middle,List.all_cons,List.all_eq_true.mp (safeInput c) _ (by simp),safeRoute];rfl
  rw [mid];rfl

theorem quietCommon : common.all quiet=true := by decide +kernel
theorem quietPlain (n : Nat) : (plain n).all quiet=true := by
  apply List.all_eq_true.mpr
  intro q h
  have a : q=153202 := (List.mem_replicate.mp h).2
  rw [a]
  decide +kernel

theorem quietRest : rest.all quiet=true := by rw [rest,List.all_append,quietPlain,quietPlain];rfl
theorem quietGate : ∀g,(Gate.commands g).all quiet=true := by decide +kernel

local instance : DecidableEq Mode := by
  intro u v
  cases u <;> cases v <;> first | exact isTrue rfl | exact isFalse (by intro e;cases e)

theorem unique (m m' : Mode) : ∀c f f',∀r : Fin 13,∀k : Fin 6,
    ((input c::route m' f')[k.val]! &&& ones 19)=predict m f r.val →
      k.val=4 ∧ r.val=6 ∧ m'=m ∧ f'=f := by
  cases m <;> cases m' <;> decide +kernel

theorem recognize (m : Mode) (f : Bool) {r k : Nat} (v : r<13)
    (u : Action) (l : k<(middle u).length)
    (e : (middle u)[k] &&& ones 19=predict m f r) :
    k=4 ∧ r=6 ∧ ∃c,u=feed m c f := by
  have p (n : Mode) (c b : Bool) (g : k<(input c::route n b).length)
      (t : (input c::route n b)[k] &&& ones 19=predict m f r) :
      k=4 ∧ r=6 ∧ ∃d,feed n c b=feed m d f := by
    have a := unique m n c f b ⟨r,v⟩ ⟨k,by rw [List.length_cons,shape] at g;exact g⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem g,
      Option.getD_some] at a
    obtain ⟨h,i,j,w⟩ := a t
    exact ⟨h,i,c,by rw [j,w]⟩
  cases u with
  | gate g => exact False.elim (silent (quietGate g) l m f v e)
  | supply c b => exact p .copy c b l e
  | controlled c b => exact p .front c b l e
  | parity c b => exact p .rear c b l e

/-- Only the fourth route command can match, at subphase six.
All binary instructions and all other positions are silent. -/
theorem separate (m : Mode) (f : Bool) {r k : Nat} (v : r<13)
    (u : Action) (l : k<(commands u).length)
    (e : (commands u)[k] &&& ones 19=predict m f r) :
    k=333 ∧ r=6 ∧ ∃c,u=feed m c f := by
  revert l
  rw [split]
  intro l e
  obtain ⟨c,d⟩ := sizes u
  by_cases h : k<common.length
  · rw [List.getElem_append_left h] at e
    exact False.elim (silent quietCommon h m f v e)
  rw [List.getElem_append_right (Nat.le_of_not_gt h)] at e
  by_cases g : k-common.length<(middle u).length
  · rw [List.getElem_append_left g] at e
    obtain ⟨i,a⟩ := recognize m f v u g e
    exact ⟨by omega,a⟩
  rw [List.getElem_append_right (Nat.le_of_not_gt g)] at e
  rw [List.length_append,List.length_append] at l
  exact False.elim (silent quietRest (k:=k-common.length-(middle u).length) (by omega) m f v e)

end Rule30.DrumEast.Lamp.Stream.Reader
