import Rule30.QueueVetoWindowProgram

/-! The generated leading letter is the first source mark on
even labels. Odd labels reduce to a nonempty cycle of 0001 words.
No launch age or suffix is used to determine those conclusions. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192

def parity (w : Word) := odd (total w)
def tape (w : Word) := Siren.encode (generated w)
def extent (n : Nat) := 16*(n+1)
def terminal (m : Nat) := read (List.replicate (m+1) .recur)
def stage (n : Nat) := index n+16*(n+1)

theorem front (w : Word) :
    (current w (index w.length)).tape=tape w ∧ (tape w).length=extent w.length ∧
    ∃ v, tape w=(!(parity w))::v := by
  rw [chosen]
  refine ⟨rfl,?_,?_⟩
  · rw [tape,Siren.size,generated,List.length_append,dim]
    have h : (reply (phase w)).length=4 := by unfold phase;split <;> rfl
    unfold extent;omega
  rw [tape,generated,phase,parity]
  cases odd (total w) <;> exact ⟨_,rfl⟩

theorem regular {w : Word} (q : parity w=true) :
    current w (stage w.length)=block (terminal (total w)) := by
  have a : generated w=read (.recur::items w) := by
    rw [generated,phase,if_pos (show odd (total w)=true from q)];rfl
  have p : (.recur::items w : Tiles).length=w.length+1 := by
    rw [List.length_cons,(sizes w).2.2]
  rw [stage,current,state,plus]
  change after (current w (index w.length)) _=_
  rw [chosen,a,←p,sweep]
  rw [show emit (.recur::items w)=no++emit (items w) from rfl,preserved,
    terminal,List.replicate_succ];rfl

theorem restore (m : Nat) : after (block (terminal m)) (16*(m+1))=block (terminal m) := by
  have e (k : Nat) : emit (List.replicate k .recur)=read (List.replicate k .recur) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change no++emit (List.replicate k .recur)=no++read (List.replicate k .recur)
      rw [ih]
  have f := sweep (List.replicate (m+1) .recur)
  rw [List.length_replicate,e] at f;exact f

theorem cycle {w : Word} (q : parity w=true) (j : Nat) :
    current w (stage w.length+16*(total w+1)*j)=block (terminal (total w)) := by
  induction j with
  | zero => exact regular q
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    exact (congrArg (fun s => after s (16*(total w+1))) ih).trans (restore _)

theorem burst (w : Word) (t : Nat) : Siren.Burst (current w t).tape ↔
    ∃ i, 4*i<t ∧ tag.marked (after (start w) i) :=
  (Siren.test _).symm.trans (Siren.onset tag (source w) t)

theorem quiet {w : Word} (q : parity w=true) (i : Nat) :
    ¬tag.marked (after (start w) i) := by
  intro g
  have z : i+1≤(total w+1)*(i+1) := Nat.le_mul_of_pos_left _ (by omega)
  have f := (burst w (stage w.length+16*(total w+1)*(i+1))).mpr
    ⟨i,by rw [Nat.mul_assoc];omega,g⟩
  rw [cycle q] at f
  exact Siren.clear _ f

theorem marker {w : Word} (q : parity w=false) :
    Siren.First tag (start w) (4*(initialSize w.length+nextSize w.length)) := by
  let i := 4*(initialSize w.length+nextSize w.length)
  have s : index w.length=4*i := by unfold i index pass;omega
  have e : ¬Siren.Burst (current w (index w.length)).tape := by
    rw [chosen];exact Siren.clear _
  have a : Siren.Burst (current w (index w.length+1)).tape := by
    rw [current,state,plus]
    change Siren.Burst (after (current w (index w.length)) 1).tape
    rw [chosen,generated,phase,if_neg (by unfold parity at q;rw [q];decide)]
    change Siren.Burst (after (packet tag 0 (some true::plain (zeros 3++data w))) 1).tape
    rw [Siren.midway _ _ _ _ _ (by decide) (by decide)]
    exact List.mem_append_right _ (show none∈[none] by simp)
  obtain ⟨j,l,p⟩ := (burst w _).mp a
  have k : ∀t<i,¬tag.marked (after (start w) t) :=
    fun t f h => e ((burst ..).mpr ⟨t,by omega,h⟩)
  have r : j=i := by
    have : ¬j<i := fun m => k j m p
    omega
  rw [r] at p
  exact ⟨p,k⟩

theorem marked (w : Word) : Halts CTS.next tag.marked (start w) ↔ parity w=false := by
  cases g : parity w
  · exact iff_of_true ⟨_,(marker g).1⟩ rfl
  exact iff_of_false (fun ⟨i,a⟩ => quiet g i a) (by decide)

private theorem frozen (s : CTS.Config program) (h : CTS.halted s) (i : Nat) :
    after s i=s := by
  have e : CTS.next s=s := by
    cases s with
    | mk ph w => change w=[] at h;subst w;rfl
  induction i with
  | zero => rfl
  | succ i ih => rw [after,iterateSource,e];exact ih

theorem active (w : Word) (k : Nat) : live program (input w) k := by
  intro i _ h
  change CTS.halted (current w i) at h
  have f (j : Nat) (e : i≤j) : (current w j).tape=[] := by
    rw [show j=i+(j-i) by omega,current,state,plus]
    change (after (current w i) _).tape=[]
    rw [frozen _ h];exact h
  cases p : parity w
  · have g := (burst w (index w.length+i+1)).mpr
      ⟨_,by unfold index pass;omega,(marker p).1⟩
    rw [f _ (by omega)] at g
    exact Siren.nil g
  have z : i≤(total w+1)*i := Nat.le_mul_of_pos_left _ (by omega)
  have a := f (stage w.length+16*(total w+1)*i) (by rw [Nat.mul_assoc];omega)
  rw [cycle p] at a
  exact List.cons_ne_nil _ _ a

end Rule30.QueueVeto.Window
