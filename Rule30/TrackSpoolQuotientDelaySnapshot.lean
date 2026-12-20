import Rule30.TrackSpoolQuotientDelayQueue

/-!
The one-sweep reader uses the same finite list of disjoint offsets for
all initial words of a given length. The two-sided seed is blank outside
a finite patch. The observations occur on a moving frame. This gives a
physical witness for each difference in the full resulting queue.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order
open HiddenFollow.Phase
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def output (p : CTS.Program) (i : Fin p.size) (n : Nat) (x : Row) : CTS.Config p :=
  ⟨Tag.rotate (p:=p) i n,
    decode p i n (Time.recover (baseTime p i n) (capacity p i n) (Time.west x 0))⟩

def offset (p : CTS.Program) (i : Fin p.size) (n k : Nat) : Int :=
  0-1-↑((Time.dial (baseTime p i n)).tap k)

variable {p : CTS.Program} (i : Fin p.size) (w : Word)

theorem disjoint (n : Nat) {k l : Nat} (h : k<l) :
    offset p i n l<offset p i n k ∧ offset p i n k<0 ∧
    -(↑(12+6120*2^k:Nat):Int) ≤offset p i n k := by
  have a := (Time.dial (baseTime p i n)).increasing h
  have b := Time.bounded (baseTime p i n) k
  unfold offset
  omega

theorem agree (n : Nat) {x y : Row}
    (e : ∀k<capacity p i n, x (offset p i n k)=y (offset p i n k)) :
    output p i n x=output p i n y := by
  rw [output,output,Time.sparse _ _ (y:=Time.west x 0) (z:=Time.west y 0) e]

theorem snapshot :
    output p i w.length (frame (board p i w) (clock p i w))=Tag.state p i w := by
  let v := data p i w
  have s : Time.recover (age v) (capacity p i w.length)
      (Time.west (frame (board p i w) (clock p i w)) 0)=
      pending p i w%2^capacity p i w.length :=
    Time.read (arrives (field v) 0 p i w) (left _ _ _) _
  have h := Tag.sweep (p:=p) i w []
  rw [List.append_nil,List.nil_append] at h
  rw [output,←costKnown,s,Nat.mod_eq_of_lt (sufficient i w),read,Tag.state,h]

theorem first {t : Nat} (h : event (board p i w) t)
    (early : ∀r<t,¬event (board p i w) r) :
    output p i w.length (frame (board p i w) t)=Tag.state p i w := by
  obtain ⟨a,b⟩ := earliest i w
  have e : t=clock p i w := by
    have l : ¬t<clock p i w := fun l => b t l h
    have r : ¬clock p i w<t := fun l => early _ l a
    omega
  rw [e,snapshot]

theorem witness (v : Word) (len : w.length=v.length)
    (h : (Tag.state p i w).tape≠(Tag.state p i v).tape) :
    ∃k<capacity p i w.length,
      run (board p i w) (clock p i w) (offset p i w.length k+↑(clock p i w))≠
      run (board p i v) (clock p i v) (offset p i w.length k+↑(clock p i v)) := by
  apply Classical.byContradiction
  intro no
  have e := agree i w.length (x:=frame (board p i w) (clock p i w))
    (y:=frame (board p i v) (clock p i v)) (fun k l => by
      exact Classical.byContradiction fun ne => no ⟨k,l,ne⟩)
  rw [snapshot,len,snapshot] at e
  exact h (congrArg CTS.Config.tape e)

end Rule30.TrackSpool.Quotient.Delay.Order
