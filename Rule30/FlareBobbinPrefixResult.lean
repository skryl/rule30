import Rule30.FlareBobbinPrefixSignal
import Rule30.ForwardLoomBobbinSuffixRaw

/-! The forced outcomes disagree with the actual moving parser on arbitrarily long inputs. Any correct detector must distinguish some continuation inside its past cone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix

open ForwardLoom.Bobbin.Fifo (Digit Tape scan load letters)
open Pulse (Word)
open Center (word_bit)
open Center.Reverse (short crop)
set_option Elab.async false
variable {x : Row} {a : Int} {b : Bool} {i t j n : Nat}

open ForwardLoom.Bobbin.Fifo
open Suffix (exhausts both)

def result (u : Word) := exhausts (ForwardLoom.Bobbin.Fifo.load u)

def Correct (e : Word → Row) := ∀u,result u ↔ Column.detects (e u)

theorem possibilities (u : Word) (m : Nat) :
    ∃v w : Word,m≤v.length ∧ m≤w.length ∧ result (u++v) ∧ ¬result (u++w) := by
  obtain ⟨v,w,h,g⟩ := both (u++List.replicate m false)
  rw [List.append_assoc] at h g
  exact ⟨List.replicate m false++v,List.replicate m false++w,by simp,by simp,h,g⟩

theorem undecided {e : Word → Row} (h : Correct e) (u : Word) (m : Nat) :
    ∃v w : Word,m≤v.length ∧ m≤w.length ∧
      Column.detects (e (u++v)) ∧ ¬Column.detects (e (u++w)) := by
  obtain ⟨v,w,l,p,y,z⟩ := possibilities u m
  exact ⟨v,w,l,p,(h _).mp y,fun c => z ((h _).mpr c)⟩

/-- A site-2 alarm must already distinguish at least one continuation
by the end of the very first observed pair. -/
theorem early {e : Word → Row} (h : Correct e) (u v : Word)
    (c : Column.pair (e (u++v)) t) (m : Nat) :
    ∃ w : Word,m≤w.length ∧ ∃ j : Int,2-↑(t+1:Nat)≤j ∧ j≤2+↑(t+1:Nat) ∧
      e (u++v) j≠e (u++w) j := by
  obtain ⟨_,w,_,l,_,z⟩ := undecided h u m
  refine ⟨w,l,?_⟩
  apply Classical.byContradiction
  intro p
  have eq (s : Nat) (b : s≤t+1) :
      run (e (u++v)) s 2=run (e (u++w)) s 2 := by
    apply light_cone
    intro j f g
    exact Classical.byContradiction (fun y => p ⟨j,by omega,by omega,y⟩)
  exact z ⟨t,(eq _ (by omega)).symm.trans c.1,(eq _ (by omega)).symm.trans c.2⟩

theorem detected (n : Nat) (b : Bool) (u : Word) :
    Column.detects (boardAt n b u) ↔ b=false := by
  have h := ready n b u
  rw [Column.equivalence h.socket.rest.ready.armed]
  cases b
  · exact iff_of_true ⟨_,h.spatial.1⟩ rfl
  exact iff_of_false h.silent (by decide)

theorem contrast (n : Nat) (b : Bool) (m : Nat) :
    ∃ u : Word,m≤u.length ∧
      (stopped (clock n (scan 0 (ForwardLoom.Bobbin.Fifo.load (records b++u)))) ↔ b=true) ∧
      (Column.detects (boardAt n b u) ↔ b=false) := by
  obtain ⟨u,v,l,r,y,z⟩ := possibilities (records b) m
  have f (w : Word) : result (records b++w) ↔
      stopped (clock n (scan 0 (ForwardLoom.Bobbin.Fifo.load (records b++w)))) :=
    halt _ rfl
  cases b
  · exact ⟨v,r,iff_of_false (fun p => z ((f v).mpr p)) (by decide),detected ..⟩
  exact ⟨u,l,iff_of_true ((f u).mp y) rfl,detected ..⟩

theorem allTargets (n : Nat) (b : Bool) (v : Word) :
    ∃ u : Word,(result (records b++u) ↔ exhausts v) ∧
      (Column.detects (boardAt n b u) ↔ b=false) := by
  obtain ⟨_,_,f⟩ := Suffix.arbitraryTape (records b)
  obtain ⟨w,e,_⟩ := f v
  exact ⟨w,e,detected ..⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix
