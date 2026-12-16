import Rule30.DrumEastLampReaderGuard

/-! The reader follows a single path fixed in advance. At every tick
its current neighborhood alone determines whether a new input result
is present. There is no need to supply a schedule or tick phase. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Recurrent (frame frame_add translate)
open Packet (Has)
open DrumMirror.Rail (copies shifted)
open Two.Feedback.Control.Dense (safe)
open Roll (atSame plain safePlain)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def path (t : Nat) : Int := -12-↑(6*t/13 : Nat)
def view (x : Row) (t : Nat) : Row := fun i => run x t (path t+i)
def date (p : Program) (j : Nat) := 39*(phase p j+110)+32

theorem slow (t : Nat) : path (t+1)=path t ∨ path (t+1)=path t-1 := by unfold path;omega

def sees (z : Row) (m : Mode) (f : Bool) :=
  (List.range 45).all fun i => z (-38+i)==(mark m f).testBit i

theorem seen (z : Row) (m : Mode) (f : Bool) :
    sees z m f=true ↔ Has z (-38) 45 (mark m f) := by
  simp only [sees,List.all_eq_true,List.mem_range,beq_iff_eq,Has]
  exact ⟨fun h i l => (h i l).symm,fun h i l => (h i l).symm⟩

/-- The mark forces the upcoming command even away from a boundary. -/
theorem predicts {x : Row} {t i r : Nat} (ht : t=13*i+r) (v : r<13)
    {m : Mode} {f : Bool} (h : sees (view (DrumMirror.Rail.shift x (-12)) t) m f=true) :
    Has (frame x (i+1)) (-19) 19 (predict m f r) := by
  have a : Has (run (DrumMirror.Rail.shift x (-12)) t) (path t-38) 45 (mark m f) := by
    intro k l
    rw [(seen ..).mp h k l,view]
    congr 1
    omega
  have b := part (a.after (m:=19+2*r) (13-r) (by omega)) (r+6*r/13) 19 (by omega)
  intro k l
  rw [predict,b k l,← run_add,shifted,frame]
  unfold path
  exact atSame (by omega) (by omega)

private theorem pauses (n : Nat) :
    (copies Gate.hold n).all safe=true ∧ (copies Gate.hold n).all quiet=true := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [copies,List.all_append,ih.1,ih.2]
    simp only [Gate.hold,List.all_append,safePlain,quietPlain]
    exact ⟨rfl,rfl⟩

private theorem interval (p : Program) (k : Nat) (l : 225≤k) :
    ∃j,3*phase p j≤k ∧ k<3*phase p (j+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases u : k<225
    · refine ⟨0,?_,?_⟩
      · rw [phase];omega
      rw [phase,phase];omega
    obtain ⟨j,a,b⟩ := ih (by omega)
    by_cases c : k+1<3*phase p (j+1)
    · exact ⟨j,by omega,c⟩
    refine ⟨j+1,by omega,?_⟩
    rw [phase]
    omega

theorem position (p : Program) (a b : Bool) (tail : Row) {k r : Nat} (v : r<13)
    {m : Mode} {f : Bool} (h : Has (frame (base p a b tail) k) (-19) 19 (predict m f r)) :
    ∃j,k=3*phase p j+333 ∧ r=6 ∧ ∃c,(p j).1=feed m c f := by
  have force {qs ys : List Nat} {x : Row} {n : Nat} (t : DrumMirror.Rail.Tape x (qs++ys))
      (s : qs.all safe=true) (l : n<qs.length)
      (e : Has (frame x n) (-19) 19 (predict m f r)) :
      qs[n] &&& Plan.Packed.ones 19=predict m f r := by
    have z := same (command t s n l) e
    rw [predict,crop,Nat.and_assoc,Nat.and_self] at z
    exact z
  by_cases q : k<(plain 225).length
  · have e := force (installed p a b tail 0).tape (safePlain 225) q h
    exact False.elim (silent (quietPlain 225) q m f v e)
  change ¬ k<225 at q
  obtain ⟨j,l,u⟩ := interval p k (by omega)
  let n := k-3*phase p j
  rw [show k=3*phase p j+n by unfold n;omega,frame_add] at h
  have t := (active p a b tail j).openSlot 0
  by_cases w : n<(commands (p j).1).length
  · obtain ⟨c,d,e⟩ := separate m f v (p j).1 w (force t.tape (safeCommands _) w h)
    exact ⟨j,by unfold n at c;omega,d,e⟩
  rw [count] at w
  rw [phase] at u
  rw [show n=660+(n-660) by omega,frame_add] at h
  have z : n-660<(Gate.waitFor (p j).2).length := by
    rw [Gate.waitFor,waitLength]
    unfold n
    omega
  have g := pauses (3*(p j).2)
  exact False.elim (silent g.2 z m f v (force (execute t).2.2.tape g.1 z h))

theorem physical (p : Program) (a b : Bool) (tail : Row) (j : Nat) (i : Int) :
    view (row p a b tail) (date p j) i=
      run (frame (frame (base p a b tail) (3*phase p j)) 330) 32 (i-14) := by
  rw [view,← frame_add]
  unfold frame
  rw [translate,← run_add,row,shifted,date,path]
  exact atSame (by omega) (by omega)

theorem picture (p : Program) (a b : Bool) (tail : Row) (j : Nat)
    {m : Mode} {c f : Bool} (e : (p j).1=feed m c f) :
    let z := view (row p a b tail) (date p j)
    let q := state p a b j
    sees z m f=true ∧ z 46=c ∧ z 57=xor c (q.1 && q.2) ∧ z 76=q.2 ∧ z 86=q.1 := by
  have t := (active p a b tail j).openSlot 0
  rw [e,feedCode,List.append_assoc] at t
  have r := (arrived t).2.2
  have u := stamp r
  have g := r.data.after (m:=41) 32 (by decide)
  obtain ⟨d,w,y,x⟩ := taps (state p a b j).1 (state p a b j).2 c
  dsimp only
  refine ⟨(seen ..).mpr ?_,?_⟩
  · intro i l
    rw [u i l,physical]
    congr 1
    omega
  rw [physical,physical,physical,physical]
  exact ⟨(g 0 (by decide)).symm.trans d,(g 11 (by decide)).symm.trans w,
    (g 30 (by decide)).symm.trans y,(g 40 (by decide)).symm.trans x⟩

/-- Exact all-tick classification of mode and polarity, even with
arbitrary waits or intervening binary gates. The test reads no clock. -/
theorem classify (p : Program) (a b : Bool) (tail : Row) (t : Nat) (m : Mode) (f : Bool) :
    sees (view (row p a b tail) t) m f=true ↔
      ∃j,t=date p j ∧ ∃c,(p j).1=feed m c f := by
  constructor
  · intro h
    have z := predicts (x:=base p a b tail) (Nat.div_add_mod t 13).symm
      (Nat.mod_lt t (by decide)) h
    obtain ⟨j,d,r,c⟩ := position p a b tail (Nat.mod_lt t (by decide)) z
    exact ⟨j,by unfold date;omega,c⟩
  rintro ⟨j,rfl,c,e⟩
  exact (picture p a b tail j e).1

end Rule30.DrumEast.Lamp.Stream.Reader
