import Rule30.WatchHeadCanalOffsetWord

/-! The source keeps the entire generated tape at the end of
the original pass. All subsequent commands and writes agree. -/
namespace Rule30.SparseTag.Square.Offset
open Tide.Duplex.Challenge (batch)
open Octet (hole)
open Pivot (domain missing)
open Depth (Walk)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
set_option maxRecDepth 4500

theorem emits (xs : Bits) : Emits (blocks xs) xs.length := by
  induction xs with
  | nil => exact idle 0
  | cons b bs ih =>
    have e : Emits (unit b) 1 := by
      cases b <;> exact (pass 0 _).iff (by decide +kernel)
    rw [blocks,List.length_cons,Nat.add_comm]
    exact e.cat ih

variable (n : Nat) (xs w : Bits)

theorem start {x : Bits} {k : Nat} (a : Emits x k) :
    Sweep 0 (x++frame (some false)) 0
      (stream (Depth.group k)++token (some false)) False := by
  exact (Sweep.join a (written (some false))).iff (by simp)

theorem splitSweep (p : domain n w) :
    ∃x y u v,x.length=before n ∧ w=x++(batch (armSize n)++y) ∧
      Sweep 0 x 0 u False ∧ Sweep 0 y 0 v False := by
  rcases p with (rfl|⟨i,l,z,rfl⟩)|⟨i,l,rfl⟩
  · refine ⟨_,frame none,_,_,lengthBefore n (raisedLength n),?_,start (more n),written none⟩
    simp only [intact,tail,List.append_assoc]
  · refine ⟨_,frame none,_,_,lengthBefore n (loweredLength n i z (Nat.le_of_lt l)),?_,
      start (less n i z (Nat.le_of_lt l)),written none⟩
    simp only [defect,tail,List.append_assoc]
  have v : (Pivot.left n i).length=294*volume n := by
    rw [Pivot.left]
    split
    · exact loweredLength n i false l
    exact raisedLength n
  have h : Emits (Pivot.left n i) (Pivot.amount n i) := by
    rw [Pivot.left,Pivot.amount]
    split
    · exact less _ _ _ (by omega)
    exact more _
  refine ⟨_,hole false,_,_,lengthBefore n v,?_,start h,Octet.neutral false⟩
  simp only [missing,Pivot.prefixBits,List.append_assoc]

variable (a : xs.length=armSize n) (p : domain n w)
include a p

theorem pair :
    ∃s,Walk (CTS.initial program (put n xs w)) (size n) s ∧
      Walk (CTS.initial program w) (size n) s := by
  have g := (recover n xs w a p).1
  have c := Pivot.fitted n p
  obtain ⟨x,y,u,v,r,rfl,h,k⟩ := splitSweep n w p
  have e := emits xs
  rw [a,Emits] at e
  have b := Walk.pass ((h.join (e.join k)).iff (show False ∨ False ∨ False ↔ False by simp))
  have d := Walk.pass ((h.join ((load (Depth.group (armSize n))).join k)).iff
    (show False ∨ False ∨ False ↔ False by simp))
  rw [split n xs r] at g ⊢
  rw [g] at b
  rw [←c]
  rw [←c] at b
  exact ⟨_,b,d⟩

theorem laterSame (i : Nat) (h : size n≤i) :
    state program (put n xs w) i=state program w i := by
  obtain ⟨s,u,v⟩ := pair n xs w a p
  unfold state
  change At (CTS.initial program (put n xs w)) _=At (CTS.initial program w) _
  rw [show i=size n+(i-size n) by omega,SparseTag.plus,SparseTag.plus,u.1,v.1]

theorem marks (i : Nat) :
    Mark (state program (put n xs w) i) ↔ Mark (state program w i) := by
  by_cases e : size n≤i
  · rw [laterSame n xs w a p i e]
  obtain ⟨s,u,v⟩ := pair n xs w a p
  exact iff_of_false (u.2 _ (by omega)) (v.2 _ (by omega))

theorem source : Reaches (CTS.initial program (put n xs w)) ↔ w=intact n := by
  rw [←Pivot.source n p]
  exact exists_congr fun i => marks n xs w a p i

theorem steady (i : Nat) (h : Couple.Path target (put n xs w) i) :
    ¬CTS.halted (state program (put n xs w) i) := by
  obtain ⟨s,u,v⟩ := pair n xs w a p
  have liveTo (j : Nat) (f : j≤size n) : ¬CTS.halted (state program w j) := by
    rcases p with (rfl|⟨k,l,z,rfl⟩)|⟨k,_,rfl⟩
    · exact (path n).live _ (by simp only [index]; omega)
    · exact Square.live n k z (Nat.le_of_lt l) _
    exact Pivot.live n k _
  by_cases l : size n≤i
  · rw [laterSame n xs w a p _ l]
    apply Pivot.steady n p
    intro j r
    have e := h j r
    by_cases f : size n≤j
    · change ¬CTS.halted (state program w j) ∧ ¬Mark (state program w j)
      rw [←laterSame n xs w a p j f]
      exact e
    exact ⟨liveTo _ (by omega),v.2 _ (by omega)⟩
  apply u.live _ i (by omega)
  rw [←v.1]
  exact liveTo _ (Nat.le_refl _)

end Rule30.SparseTag.Square.Offset
