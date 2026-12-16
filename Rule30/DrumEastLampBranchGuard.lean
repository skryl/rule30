import Rule30.DrumEastLampBranchMarker

/-! Uniqueness of the dedicated gate-6 marker on an ordinary infinite
branch program. One 45-site test inspects every tick, with no reference
to the input, the transition maps, or the tick count. -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame frame_add)
open Packet (Has evolve)
open Plan.Packed (ones)
open DrumMirror.Rail (shift shifted)
open Roll (atSame plain safePlain)
open Two.Feedback.Control.Dense (safe)
open Stream.Reader (part crop view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

def predict (r : Nat) := crop (evolve marker (13-r)) (r+6*r/13) 19
def quiet (q : Nat) := !(((List.range 13).map predict).contains (q &&& ones 19))

theorem silent {qs : List Nat} (h : qs.all quiet=true) {k : Nat} (l : k<qs.length)
    {r : Nat} (v : r<13) : qs[k] &&& ones 19≠predict r := by
  intro e
  have g := List.all_eq_true.mp h _ (List.getElem_mem l)
  have p : ((List.range 13).map predict).contains (predict r)=true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r,List.mem_range.mpr v,rfl⟩)
  rw [quiet,e,p] at g
  contradiction

def panel (k : Nat) (d f : Bool) :=
  if k<16 then Gate.commands (gate k)
  else Stream.input (xor d f)::
    (if k<18 then Stream.route .front (xor f (negative k)) else
    if k<32 then route (xor f (negative k)) else Extra.path (xor f (negative k)) (extra k))

theorem split (k : Nat) (d f : Bool) :
    script k d f=Stream.Reader.common++(panel k d f++Stream.Reader.rest) := by
  rw [script,panel]
  split
  · exact Stream.Reader.split (.gate (gate k))
  rw [suffix]
  split <;> (try split) <;>
    simp only [Extra.after,Extra.finish,Stream.Reader.common,Stream.Reader.rest,Stream.left,Stream.after,
      Stream.finish,after,finish,List.append_assoc,List.cons_append,List.nil_append]

theorem safeScript (k : Nat) (d f : Bool) : (script k d f).all safe=true := by
  rw [script]
  split
  · exact Stream.Reader.safeCommands (.gate (gate k))
  rw [suffix]
  split
  · exact Stream.Reader.safeCommands (.controlled (xor d f) (xor f (negative k)))
  have r := Stream.Reader.safeCommands (.supply (xor d f) false)
  rw [Stream.commands,Stream.offer,List.all_append,Bool.and_eq_true] at r
  split
  · rw [after,List.all_append,List.all_append,r.1,protectedFinish,safePlain]
    rfl
  rw [Extra.after,List.all_append,List.all_append,r.1,Extra.protectedFinish,safePlain]
  rfl

theorem quietPlain (n : Nat) : (plain n).all quiet=true := by
  apply List.all_eq_true.mpr
  intro q h
  rw [(List.mem_replicate.mp h).2]
  decide +kernel

theorem quietCommon : Stream.Reader.common.all quiet=true := by decide +kernel
theorem quietRest : Stream.Reader.rest.all quiet=true := by
  rw [Stream.Reader.rest,List.all_append,quietPlain,quietPlain];rfl

theorem routes : ∀c f,(Stream.input c::Stream.route .front f).all quiet=true ∧
    (Stream.input c::route f).all quiet=true := by decide +kernel

theorem extraQuiet : ∀c f i,(Stream.input c::Extra.path f i).all quiet=true := by decide +kernel

theorem onlyGate : ∀g : Gate.Op,∀i : Fin 6,∀r : Fin 13,
    ((Gate.commands g)[i.val]! &&& ones 19)=predict r.val →
      g.val=6 ∧ i.val=4 ∧ r.val=6 := by decide +kernel

theorem atPanel (k : Nat) (d f : Bool) {i r : Nat} (v : r<13)
    (l : i<(panel k d f).length) (e : (panel k d f)[i] &&& ones 19=predict r) :
    k=6 ∧ i=4 ∧ r=6 := by
  revert l
  rw [panel]
  split
  · rename_i p
    intro l e
    have c : (Gate.commands (gate k)).length=6 :=
      (show ∀g,(Gate.commands g).length=6 by decide +kernel) _
    have z := onlyGate (gate k) ⟨i,by omega⟩ ⟨r,v⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem l,
      Option.getD_some] at z
    obtain ⟨q,h⟩ := z e
    change k%16=6 at q
    exact ⟨by omega,h⟩
  split
  · intro l e
    exact False.elim (silent (routes _ _).1 l v e)
  split
  · intro l e
    exact False.elim (silent (routes _ _).2 l v e)
  intro l e
  exact False.elim (silent (extraQuiet _ _ _) l v e)

theorem separate (k : Nat) (d f : Bool) {i r : Nat} (v : r<13)
    (l : i<(script k d f).length) (e : (script k d f)[i] &&& ones 19=predict r) :
    k=6 ∧ i=333 ∧ r=6 := by
  revert l
  rw [split]
  intro l e
  by_cases h : i<Stream.Reader.common.length
  · rw [List.getElem_append_left h] at e
    exact False.elim (silent quietCommon h v e)
  rw [List.getElem_append_right (Nat.le_of_not_gt h)] at e
  by_cases g : i-Stream.Reader.common.length<(panel k d f).length
  · rw [List.getElem_append_left g] at e
    obtain ⟨q,h,u⟩ := atPanel k d f v g e
    rw [show Stream.Reader.common.length=329 by rfl] at h
    exact ⟨q,by omega,u⟩
  rw [List.getElem_append_right (Nat.le_of_not_gt g)] at e
  rw [List.length_append,List.length_append] at l
  exact False.elim (silent quietRest (k:=i-Stream.Reader.common.length-(panel k d f).length)
    (by omega) v e)

theorem predicts {x : Row} {t i r : Nat} (ht : t=13*i+r) (v : r<13)
    (h : observes (view (DrumMirror.Rail.shift x (-12)) t)=true) :
    Has (frame x (i+1)) (-19) 19 (predict r) := by
  have a : Has (run (DrumMirror.Rail.shift x (-12)) t) (Stream.Reader.path t-38) 45 marker := by
    intro k l
    rw [(observed _).mp h k l,view]
    congr 1
    omega
  have b := part (a.after (m:=19+2*r) (13-r) (by omega)) (r+6*r/13) 19 (by omega)
  intro k l
  rw [predict,b k l,← run_add,DrumMirror.Rail.shifted,frame,Stream.Reader.path]
  exact atSame (by omega) (by omega)

theorem position (p : Program) (a b : Bool) (tail : Row) {k r : Nat} (v : r<13)
    (h : Has (frame (base p a b tail) k) (-19) 19 (predict r)) :
    ∃j,k=558+660*j ∧ r=6 ∧ (p j).1=6 := by
  have force {qs ys : List Nat} {x : Row} {n : Nat} (t : DrumMirror.Rail.Tape x (qs++ys))
      (s : qs.all safe=true) (l : n<qs.length) (e : Has (frame x n) (-19) 19 (predict r)) :
      qs[n] &&& ones 19=predict r := by
    have z := Stream.Reader.same (Stream.Reader.command t s n l) e
    rw [predict,crop,Nat.and_assoc,Nat.and_self] at z
    exact z
  by_cases q : k<(plain 225).length
  · have u := (installed p a b tail 0).tape
    rw [prior,← List.append_nil (plain 225)] at u
    exact False.elim (silent (quietPlain 225) q v (force u (safePlain 225) q h))
  change ¬ k<225 at q
  let j := (k-225)/660
  let i := (k-225)%660
  have t := (ready p a b tail j 0).tape
  rw [issued] at t
  rw [show k=225+660*j+i by unfold j i;omega,frame_add] at h
  have l : i<(script (p j).1 (p j).2 (Stream.sign (prior p j))).length := by
    rw [count];unfold i;omega
  obtain ⟨x,y,z⟩ := separate _ _ _ v l (force t (safeScript ..) l h)
  exact ⟨j,by unfold j i at *;omega,z,x⟩

theorem classified (p : Program) (a b : Bool) (tail : Row) (t : Nat) :
    observes (view (row p a b tail) t)=true ↔
      ∃j,t=7247+8580*j ∧ (p j).1=6 := by
  constructor
  · intro h
    have z := predicts (x:=base p a b tail) (Nat.div_add_mod t 13).symm
      (Nat.mod_lt t (by decide)) h
    obtain ⟨j,d,r,c⟩ := position p a b tail (Nat.mod_lt t (by decide)) z
    exact ⟨j,by omega,c⟩
  rintro ⟨j,rfl,e⟩
  exact (picture p a b tail j e).1

end Rule30.DrumEast.Lamp.Branch
