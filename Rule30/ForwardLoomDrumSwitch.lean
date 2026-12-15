import Rule30.ForwardLoomDrumRelay
import Rule30.ForwardLoomDrumResult

/-!
The lower clock remains intact throughout a one-bit rerouting.
At an ordinary pulse with zero entering a Turn, repairing the very
first mismatch makes the crossing retain zero. -/
namespace Rule30.ForwardLoom.Drum.Relay
open Weave Weave.Block HiddenTile
open Ruler (frame)
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
variable {x : Row} {j k : Int} {p : Nat} {bs : List Block}

theorem low_flip (h : Low x j p) (u : j≤k) : Low (flip x k) j p := by
  intro i hi;rw [flip,if_neg (by omega),h _ hi]

theorem cold_flip (h : Cold x j p bs) (u : j≤k) : Cold (flip x k) j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    refine ⟨?_,ih h.2 (by omega)⟩
    intro i hi
    rw [flip,if_neg (by omega),h.1 i hi]

theorem entering :
    0<state0.count ∧ state0.width 0=1276 ∧
    state0.value 0=((2^1242*tip false+field turn 2) ^^^ 2^1242) ∧
    state954.count=1 ∧ state954.width 0=34 ∧ state954.value 0=tip false := by
  decide +kernel

theorem input (h : Hot x j false (turn::bs)) :
    state0.On (flip x j) (j-1242) := by
  obtain ⟨c,w⟩ := h
  rw [Cold] at c
  obtain ⟨n,a,b,_⟩ := entering
  refine ⟨0,n,?_⟩
  rw [a,b]
  have f := flip_at (Pace.join c.1 w (field_step turn (phase false)).1) 1242
  rw [show j-↑(span turn)+↑(1242:Nat)=j by rw [show span turn=1242 by rfl];omega] at f
  exact f

theorem pending (h : Hot x j false (turn::bs)) :
    Cold (flip x j) (j-1242) 34 bs :=
  cold_flip h.enter.1 (by change j-1242≤j;omega)

theorem switch (h : Hot x j false (turn::bs)) :
    Hot (frame (flip x j) 954) (j-1242) false bs := by
  obtain ⟨f,i,u,v⟩ := rerouted (input h)
  obtain ⟨_,_,_,l,a,d⟩ := entering
  rw [l] at u
  rw [show i=0 by omega,a,d] at v
  exact ⟨((pending h).wait f).adjust (by decide),v⟩

theorem before (h : Hot x j false (turn::bs)) {r : Nat} (u : r<954+time bs false) :
    Strip (frame (flip x j) r) (j-1242-↑(width bs)) 2 (pair (34+offset bs+r)) := by
  by_cases e : r<954
  · have f := (rerouted (input h)).1
    have z := ((pending h).wait (t:=r) fun t v => f t (by omega)).last (f r e)
    rw [show 34+r+offset bs=34+offset bs+r by omega] at z
    exact z
  have z := (switch h).idle (t:=r-954) (by omega)
  rw [←Ruler.add,show 954+(r-954)=r by omega,pair,
    show (phase false+offset bs+(r-954))%34=(34+offset bs+r)%34 by
      rw [show phase false=2 by rfl];omega] at z
  exact z

theorem arrived (h : Hot x j false (turn::bs)) :
    pulse (frame (flip x j) (954+time bs false)) (j-1242-↑(width bs)) (state bs false) := by
  rw [Ruler.add]
  exact (switch h).arrive

end Rule30.ForwardLoom.Drum.Relay
