import Rule30.DrumEastLampDoubleFeedback

/-! The old front marker with positive pin polarity remains unique in
the enlarged instruction set. It reports the input and both live bits
at the same instant. No date arithmetic occurs in the local test. -/
namespace Rule30.DrumEast.Lamp.Branch.Mealy
open Recurrent (frame frame_add translate)
open Packet (Has)
open Plan.Packed (ones)
open Roll (atSame plain safePlain)
open Stream.Reader (view sees seen)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

def showing (k : Nat) (f : Bool) := 16≤k ∧ k<18 ∧ xor f (negative k)=false
def visible (p : Program) (i : Nat) := showing (p i).1 (Stream.sign (prior p i))
def stamp (z : Row) := sees z .front false

theorem quietRoutes : ∀c f,(Stream.input c::route f).all Stream.Reader.quiet=true ∧
    ∀i,(Stream.input c::Extra.path f i).all Stream.Reader.quiet=true := by decide +kernel

theorem panelAt (k : Nat) (d f : Bool) {i r : Nat} (v : r<13)
    (l : i<(panel k d f).length)
    (e : (panel k d f)[i] &&& ones 19=Stream.Reader.predict .front false r) :
    i=4 ∧ r=6 ∧ showing k f := by
  revert l
  rw [panel]
  split
  · intro l e
    exact False.elim (Stream.Reader.silent (Stream.Reader.quietGate _) l .front false v e)
  rename_i w
  split
  · rename_i h
    intro l e
    have q := Stream.Reader.unique .front .front (xor d f) false (xor f (negative k))
      ⟨r,v⟩ ⟨i,by rw [List.length_cons,Stream.Reader.shape] at l;exact l⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem l,
      Option.getD_some] at q
    obtain ⟨a,b,_,g⟩ := q e
    exact ⟨a,b,by omega,h,g⟩
  split
  · intro l e
    exact False.elim (Stream.Reader.silent (quietRoutes _ _).1 l .front false v e)
  intro l e
  exact False.elim (Stream.Reader.silent ((quietRoutes _ _).2 _) l .front false v e)

theorem instruction (k : Nat) (d f : Bool) {i r : Nat} (v : r<13)
    (l : i<(script k d f).length)
    (e : (script k d f)[i] &&& ones 19=Stream.Reader.predict .front false r) :
    i=333 ∧ r=6 ∧ showing k f := by
  revert l
  rw [Branch.split]
  intro l e
  by_cases h : i<Stream.Reader.common.length
  · rw [List.getElem_append_left h] at e
    exact False.elim (Stream.Reader.silent Stream.Reader.quietCommon h .front false v e)
  rw [List.getElem_append_right (Nat.le_of_not_gt h)] at e
  by_cases g : i-Stream.Reader.common.length<(panel k d f).length
  · rw [List.getElem_append_left g] at e
    obtain ⟨q,r,s⟩ := panelAt k d f v g e
    rw [show Stream.Reader.common.length=329 by rfl] at q
    exact ⟨by omega,r,s⟩
  rw [List.getElem_append_right (Nat.le_of_not_gt g)] at e
  rw [List.length_append,List.length_append] at l
  exact False.elim (Stream.Reader.silent Stream.Reader.quietRest
    (k:=i-Stream.Reader.common.length-(panel k d f).length) (by omega) .front false v e)

theorem position (p : Program) (a b : Bool) (tail : Row) {k r : Nat} (v : r<13)
    (h : Has (frame (base p a b tail) k) (-19) 19 (Stream.Reader.predict .front false r)) :
    ∃j,k=558+660*j ∧ r=6 ∧ visible p j := by
  have force {qs ys : List Nat} {x : Row} {n : Nat} (t : DrumMirror.Rail.Tape x (qs++ys))
      (s : qs.all safe=true) (l : n<qs.length)
      (e : Has (frame x n) (-19) 19 (Stream.Reader.predict .front false r)) :
      qs[n] &&& ones 19=Stream.Reader.predict .front false r := by
    have z := Stream.Reader.same (Stream.Reader.command t s n l) e
    rw [Stream.Reader.predict,Stream.Reader.crop,Nat.and_assoc,Nat.and_self] at z
    exact z
  by_cases q : k<(plain 225).length
  · have u := (installed p a b tail 0).tape
    rw [prior,← List.append_nil (plain 225)] at u
    exact False.elim (Stream.Reader.silent (Stream.Reader.quietPlain 225) q .front false v
      (force u (safePlain 225) q h))
  change ¬ k<225 at q
  let j := (k-225)/660
  let i := (k-225)%660
  have t := (ready p a b tail j 0).tape
  rw [issued] at t
  rw [show k=225+660*j+i by unfold j i;omega,frame_add] at h
  have l : i<(script (p j).1 (p j).2 (Stream.sign (prior p j))).length := by
    rw [count];unfold i;omega
  obtain ⟨x,y,z⟩ := instruction _ _ _ v l (force t (safeScript ..) l h)
  exact ⟨j,by unfold j i at *;omega,y,z⟩

theorem camera (p : Program) (a b : Bool) (tail : Row) (j : Nat) (i : Int) :
    view (row p a b tail) (7247+8580*j) i=
      run (frame (origin p a b tail j) 330) 32 (i-14) := by
  rw [view,origin,← frame_add]
  unfold frame
  rw [translate,← run_add,row,DrumMirror.Rail.shifted,Stream.Reader.path]
  exact atSame (by omega) (by omega)

theorem picture (p : Program) (a b : Bool) (tail : Row) (j : Nat) (h : visible p j) :
    let z := view (row p a b tail) (7247+8580*j)
    let q := state p a b j
    let c := xor (p j).2 (Stream.sign (prior p j))
    stamp z=true ∧ z 46=c ∧ z 57=xor c (q.1 && q.2) ∧ z 76=q.2 ∧ z 86=q.1 := by
  obtain ⟨l,u,w⟩ := h
  have t := ready p a b tail j 0
  rw [issued,script,if_neg (by omega),suffix,if_pos u,w,List.append_assoc] at t
  have r := (Stream.arrived t).2.2
  have mark := Stream.Reader.stamp (m:=.front) (f:=false) r
  have g := r.data.after (m:=41) 32 (by decide)
  obtain ⟨d,v,y,x⟩ := Stream.Reader.taps (state p a b j).1 (state p a b j).2
    (xor (p j).2 (Stream.sign (prior p j)))
  dsimp only
  refine ⟨(seen ..).mpr ?_,?_⟩
  · intro i hi
    rw [mark i hi,camera]
    congr 1
    omega
  rw [camera,camera,camera,camera]
  exact ⟨(g 0 (by decide)).symm.trans d,(g 11 (by decide)).symm.trans v,
    (g 30 (by decide)).symm.trans y,(g 40 (by decide)).symm.trans x⟩

theorem classified (p : Program) (a b : Bool) (tail : Row) (t : Nat) :
    stamp (view (row p a b tail) t)=true ↔ ∃j,t=7247+8580*j ∧ visible p j := by
  constructor
  · intro h
    have z := Stream.Reader.predicts (x:=base p a b tail) (m:=.front) (f:=false)
      (Nat.div_add_mod t 13).symm (Nat.mod_lt t (by decide)) h
    obtain ⟨j,d,r,c⟩ := position p a b tail (Nat.mod_lt t (by decide)) z
    exact ⟨j,by omega,c⟩
  rintro ⟨j,rfl,e⟩
  exact (picture p a b tail j e).1

end Rule30.DrumEast.Lamp.Branch.Mealy
