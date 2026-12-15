import Rule30.DoubleTapeWaveStation

/-! First-answer detection at an arbitrary sufficiently distant
physical station. The entire trace up to the reply bit is independent
of the later or coincident geometric endpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Direction.Cascade (Armed Digit)
set_option Elab.async false

theorem consume {ds : List Digit} {x : Row} {j : Int}
    (h : ∀ i<j, x i=Direction.Cascade.stream j ds i) :
    ∀ i<j-16*ds.length,
      frame x (8*ds.length) i=Direction.Cascade.profile (j-16*ds.length) i := by
  induction ds generalizing x j with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
      Ruler.origin,Direction.Cascade.stream] using h
  | cons d ds ih =>
    have down (u : Int) (hu : u<j-16) : frame x 8 u=Direction.Cascade.stream (j-16) ds u := by
      rw [←Direction.Cascade.stream.advance j d ds u hu]
      apply light_cone
      intro i _ _
      exact h i (by omega)
    rw [List.length_cons,show 8*(ds.length+1)=8+8*ds.length by omega,Ruler.add,
      show j-16*↑(ds.length+1:Nat)=j-16-16*ds.length by omega]
    exact ih down

def travel (b n : Nat) := Direction.Cascade.clock n (Direction.Cascade.width b)
def post (b n k : Nat) := station (line b) k+travel b n
def reply (b n k : Nat) := travel b n+8*k+1
def Far (b n k : Nat) :=
  2≤k ∧ post b n k+travel b n+23<Direction.Cascade.seam (operand b) (505*n+1)

variable {x y : Row} {b n m l k : Nat}

theorem armedProfile (h : Armed x (operand b) n m) (le : n≤m) :
    ∀ i<line b, answer x b n i=Direction.Cascade.profile (line b) i := by
  have e := consume (h.launch le).2.2
  rw [show (operand b).length=Direction.Cascade.width b from Direction.Cascade.digits.length _ _] at e
  unfold answer Direction.Cascade.clock line
  rw [Ruler.add]
  exact e

theorem Far.early (f : Far b n k) (h : Armed x (operand b) n m)
    (t : Nat) (ht : t<travel b n) : ¬tag x (post b n k) t := by
  let r := 505*n+1
  let d := k+r+Direction.Cascade.width b
  let p := Direction.Cascade.profile (Direction.Cascade.anchor r)
  have bound := f.2
  have upper := Direction.Cascade.seam.low (operand b) (505*n+1)
  have movePost : post b n k+7=station (Direction.Cascade.anchor r) d := by
    unfold post station line travel Direction.Cascade.clock d Direction.Cascade.anchor r
    omega
  have time : 7+travel b n=8*(r+Direction.Cascade.width b) := by
    unfold travel Direction.Cascade.clock r
    omega
  have lo := f.1
  have ok : 7+t+9<8*d := by unfold d;omega
  intro seen
  have found : tag p (station (Direction.Cascade.anchor r) d) (7+t) := by
    rw [←movePost,tag.translate,show post b n k+7-↑(7:Nat)=post b n k by omega]
    intro i hi
    rw [←seen i hi]
    apply light_cone
    intro j _ _
    rw [h.2 j (by omega),Direction.Cascade.quiet.lower _ _ _ (by omega)]
  have := (firstTag (x:=p) (j:=Direction.Cascade.anchor r) (fun _ _ => rfl) d _ (by omega)).mp found
  omega

theorem Far.deliver (f : Far b n k) (h : Armed x (operand b) n m) (le : n≤m) :
    First x (post b n k) (reply b n k-10) (decide (n=m ∧ b=0)) := by
  obtain ⟨a,e⟩ := armed h le
  have arrived := a.arrival (armedProfile h le) k f.1
  rw [e] at arrived
  have lo := f.1
  have t : reply b n k-10=travel b n+(8*k-9) := by unfold reply;omega
  rw [t]
  refine ⟨?_,?_,?_⟩
  · rw [tag.translate,post,Int.add_sub_cancel]
    exact arrived.1
  · intro u hu
    by_cases low : u<travel b n
    · exact f.early h u low
    rw [show u=travel b n+(u-travel b n) by omega,tag.translate,post,Int.add_sub_cancel]
    exact arrived.2.1 _ (by omega)
  rw [Nat.add_assoc,readLater,post,Int.add_sub_cancel]
  exact arrived.2.2

theorem Far.identical (f : Far b n k) (h : Armed x (operand b) n m) (le : n≤m)
    (g : Armed y (operand b) n l) (le' : n≤l) (t : Nat) (ht : t<reply b n k) :
    run x t (post b n k)=run y t (post b n k) := by
  by_cases low : t<travel b n
  · have bound := f.2
    have upper := Direction.Cascade.seam.low (operand b) (505*n+1)
    apply light_cone
    intro i _ _
    rw [h.2 i (by omega),g.2 i (by omega)]
  rw [show t=travel b n+(t-travel b n) by omega,readLater,readLater,post,Int.add_sub_cancel]
  unfold reply at ht
  apply light_cone
  intro i _ _
  have hi : i<line b := by unfold station at *;omega
  exact (armedProfile h le i hi).trans (armedProfile g le' i hi).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
