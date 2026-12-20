import Rule30.GridRevisitVisitQuadPulseBeatTrace

/-!
At the second marker the pending western data are independent of both the outcome and the site tested. Assigning only the earlier zero flag or only the register bit suffices to choose between the two markers.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Divider
open Twin.Stage
open Field.Link

def pilot := (digits "0212122012212").reverse
def Output (x : Tape) (n : Nat) (u : Tape) (b : Bool) :=
  Running x (n+73) 0 b ∧ drop x (n+73)=fillTrace rest (fillTrace pilot u)

variable {x : Tape} {n i : Nat} {v b c : Bool}

private theorem pass (e : State x n v b c) {j m : Nat} {g u : Trace}
    (f : Future x (n+12+j) g) (q : examine m ((gate b c) >>> j) [] g u=true)
    (l : 4≤g.length) (w : j+(m+2)≤61) : Future x (n+12+j+(m+2)) u := by
  have p : Window x (n+12+j) (m+2) ((gate b c) >>> j).testBit := by
    intro k a
    rw [Nat.add_assoc,e.2 _ (by omega),Nat.testBit_shiftRight]
  rw [past_irrelevant l _ _ _ (trace x (n+12+j) 4)] at q
  exact examine_ok (by omega) p rfl f q

theorem State.emit (e : State x n v b c) (l : v=b ∨ c=false) :
    Future x (n+73) (rest.reverse++Field.register ((!b) ^^ c)) := by
  have g := pass (j:=0) e e.1 (check1 v b c l) (by cases v <;> decide) (by decide)
  have q := pass (j:=16) e g (check2 v b c l)
    (by cases v <;> cases b <;> cases c <;> decide) (by decide)
  have u := pass (j:=30) e q (check3 v b c l)
    (by cases v <;> cases b <;> cases c <;> decide) (by decide)
  exact pass (j:=45) e u (check4 v b c l)
    (by cases v <;> cases b <;> cases c <;> decide) (by decide)

theorem State.done (e : State x n v b c) (l : v=b ∨ c=false) {u : Tape}
    (s : drop x (n+73)=fillTrace pilot u) : Output (steps x 34) n u ((!b) ^^ c) := by
  obtain ⟨g,q⟩ := Live.split (e.emit l)
  have y : trace (steps x 34) (n+73) 34=rest := g
  exact ⟨⟨rfl,⟨q⟩⟩,by rw [Repeat.before,y,s]⟩

theorem history (hn : 2≤n) (p : Prep x n) :
    drop (steps x 13) (n+73)=fillTrace pilot (drop x (n+73)) := by
  have u : trace (steps x 13) (n+73) 13=pilot := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at p ⊢
    have f : free 71 (Range.pack raw 71) pilot.reverse=true := by decide +kernel
    have v := free_ok (Range.inside (l:=71) p) f
    rw [Future,List.reverse_reverse,List.length_reverse] at v
    exact v
  rw [Repeat.before,u]

theorem launch (hn : 2≤n) (a : Running x n i false) (q : Prep x n) :
    Output (steps x 47) n (drop x (n+73)) (!(i==0)) := by
  have g := (enter hn a q).done (.inr rfl) (history hn q)
  rw [Bool.xor_false] at g
  rw [show 47=13+34 from rfl,steps_add];exact g

theorem flag (hn : 2≤n) (a : Running x n i false) (q : Prep x n) (z : Bool) :
    Output (steps (set x n 13 12 z) 34) n (drop x (n+73)) (!z) := by
  have s : drop (set x n 13 12 z) (n+73)=fillTrace pilot (drop x (n+73)) := by
    rw [←history hn q]
    funext j;exact if_neg (by omega : n+73+j≠n+12)
  have g := ((enter hn a q).flag z).done (.inr rfl) s
  rwa [Bool.xor_false] at g

theorem low (hn : 2≤n) (a : Running x n i false) (q : Prep x n) (z : Bool) :
    Output (steps (set x n 13 14 z) 34) n (drop x (n+73)) ((!(i==0)) ^^ z) := by
  have s : drop (set x n 13 14 z) (n+73)=fillTrace pilot (drop x (n+73)) := by
    rw [←history hn q]
    funext j;exact if_neg (by omega : n+73+j≠n+14)
  exact ((enter hn a q).low z).done (.inl rfl) s

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
