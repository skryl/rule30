import Rule30.WatchHeadCanalOctetResult

/-! Extend the source promise by deleting the terminator E, with
or without one ordinary U deletion. All these new negative inputs
continue writing indefinitely. -/
namespace Rule30.SparseTag.Octet.Pivot
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (retain emit put)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Tide.Duplex.Challenge (batch)
open Depth (Walk)

def left (n i : Nat) := if i<n then batch i++(hole false++batch (n-i)) else batch (n+1)
def prefixBits (n i : Nat) := left n i++(frame (some false)++batch n)
def missing (n i : Nat) := prefixBits n i++hole false
def closedWord (n i : Nat) := prefixBits n i++frame none
def bodyAt (n i : Nat) := body (if i<n then n else n+1) n
def domain (n : Nat) (w : Bits) := promised n w ∨ ∃i≤n,w=missing n i

variable (n i : Nat)

theorem closedEq : closedWord n i=if i<n then defect n i false else intact n := by
  rw [closedWord,prefixBits,left,complete,defect,tail]
  split <;> simp [List.append_assoc]

theorem prefixLength : (prefixBits n i).length=14*(2*n+2) := by
  have h : (closedWord n i).length=size n := by
    rw [closedEq]
    split
    · rename_i l
      exact width n i false (by omega)
    exact length _
  rw [closedWord,List.length_append,show (frame none).length=14 from rfl,size] at h
  omega

theorem missingLength : (missing n i).length=size n := by
  rw [missing,List.length_append,prefixLength,show (hole false).length=14 from rfl,size];omega

theorem fitted {w : Bits} (p : domain n w) : w.length=size n := by
  rcases p with h|⟨k,_,rfl⟩
  · exact formed n h
  exact missingLength _ _

theorem prep :
    Sweep 0 (missing n i) 0 (stream (letters (bodyAt n i))) False := by
  have a : Sweep 0 (left n i) 0 (stream (Depth.group (if i<n then n else n+1))) False := by
    rw [left]
    split
    · rename_i h
      have g := (load (Depth.group i)).join ((neutral false).join (load (Depth.group (n-i))))
      rw [List.nil_append,←stream_append,←Depth.add,Nat.add_sub_of_le (by omega)] at g
      exact g.iff (by simp)
    exact load _
  have b := (a.join ((written (some false)).join (load (Depth.group n)))).join (neutral false)
  simp only [List.append_nil,←stream_append] at b
  have e : letters (bodyAt n i)=Depth.group (if i<n then n else n+1)++
      ([some false]++Depth.group n) := by
    simp [letters,bodyAt,body,Depth.group]
  rw [e]
  exact b.iff (by simp)

theorem never : ¬Reaches (CTS.initial program (missing n i)) := by
  change ¬Reaches (atPhase 0 (missing n i))
  rw [(prep n i).whole,false_or]
  exact openEnd (-1) _

private theorem retained (z : Int) (xs : Bits) (h : false∈xs) : false∈retain z xs := by
  induction xs generalizing z with
  | nil => simp at h
  | cons x xs ih =>
    rw [retain,List.mem_append]
    rcases List.mem_cons.mp h with rfl|g
    · exact .inl (by simp [emit])
    exact .inr (ih _ g)

private theorem nonempty {xs : Bits} (h : false∈xs) : stream (letters xs)≠[] := by
  intro e
  have g := lineSize (letters xs)
  rw [e,List.length_nil,letters,List.length_map] at g
  have s : 0<xs.length := List.length_pos_of_mem h
  omega

private theorem writing (z : Int) (xs : Bits) (h : false∈xs) (k : Nat) :
    ¬CTS.halted (At (atPhase (gate z) (stream (letters xs))) k) := by
  induction k using Nat.strongRecOn generalizing z xs with
  | ind k ih =>
    have a := Walk.pass (update z xs)
    by_cases g : k<(stream (letters xs)).length
    · exact a.live (nonempty (retained z xs h)) k g
    have l : 0<(stream (letters xs)).length := by
      cases e : stream (letters xs) with
      | nil => exact False.elim (nonempty h e)
      | cons => exact Nat.zero_lt_succ _
    rw [show k=(stream (letters xs)).length+(k-(stream (letters xs)).length) by omega,
      SparseTag.plus,a.1]
    exact ih _ (by omega) _ _ (retained _ _ h)

theorem live (k : Nat) : ¬CTS.halted (state program (missing n i) k) := by
  have h : false∈bodyAt n i := by simp [bodyAt,body]
  have a := Walk.pass (prep n i)
  by_cases g : k<(missing n i).length
  · exact a.live (nonempty h) k g
  change ¬CTS.halted (At (atPhase 0 (missing n i)) k)
  rw [show k=(missing n i).length+(k-(missing n i).length) by omega,SparseTag.plus,a.1]
  exact writing (-1) _ h _

end Rule30.SparseTag.Octet.Pivot
