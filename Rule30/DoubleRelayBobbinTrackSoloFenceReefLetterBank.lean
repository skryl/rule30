import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterArray
import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterEdit
import Rule30.DoubleRelayBobbinTrackSoloFenceReefStream

/-! A finite row patch stores independent pairs. No western preparation is needed for a delivery from the first high, irrespective of all later marks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open Door

abbrev Data := Stream.Data
def mark := Stream.mark

/-- Slot spacing is 15g.  Two switches per slot, one from each
operand. The code below never searches for the first active result. -/
def loc (g n i : Nat) : Int := 15*↑(g*(n+i+1))
def change (d : Int) (p : Bool × Bool) (s : Int) :=
  if s=d+2 then p.1 else if s=d+3 then !p.2 else false

def board (g n : Nat) (p : Data) : Row := fun s =>
  stock s ^^ (List.range n).any (fun j => change (loc g n j) (p j) s)

variable {n g i j k : Nat} {p : Data} {s : Int} {x : Row} {d : Int}

theorem sep (g n : Nat) (u : i<j) : loc g n i+15*↑g≤loc g n j := by
  have a := Nat.mul_le_mul_left g (show n+i+1+1≤n+j+1 by omega)
  rw [Nat.mul_succ] at a
  unfold loc;omega

theorem alone (e : i<n) (_v : 2≤g)
    (a : loc g n i-15*↑g+3<s) (b : s<loc g n i+15*↑g+2) :
    board g n p s=(stock s ^^ change (loc g n i) (p i) s) := by
  rw [board]
  have m : (List.range n).any (fun j => change (loc g n j) (p j) s)=true ↔
      change (loc g n i) (p i) s=true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,u,h⟩
      by_cases f : i=j
      · rwa [f]
      have q : s=loc g n j+2 ∨ s=loc g n j+3 := by
        rw [change] at h
        split at h
        · exact Or.inl (by assumption)
        split at h
        · exact Or.inr (by assumption)
        contradiction
      rcases Nat.lt_or_gt_of_ne f with l|l
      · have := sep g n l;omega
      have := sep g n l;omega
    exact fun h => ⟨i,List.mem_range.mpr e,h⟩
  rw [Bool.eq_iff_iff.mpr m]

theorem unaltered (e : i<n) (v : 2≤g)
    (a : loc g n i-15*↑g+3<s) (b : s<loc g n i+2) :
    board g n p s=stock s := by
  rw [alone e v a (by omega),change,if_neg (by omega),if_neg (by omega),Bool.xor_false]

theorem gates (p : Data) (e : i<n) (v : 2≤g) :
    result (board g n p) (loc g n i+2)=mark p i := by
  rw [result,alone e v (s:=loc g n i+2) (by omega) (by omega),
      alone e v (s:=loc g n i+2+1) (by omega) (by omega),
      alone e v (s:=loc g n i+2+2) (by omega) (by omega),
      cycle (i:=loc g n i+2) (j:=2) (by unfold loc;omega),
      cycle (i:=loc g n i+2+1) (j:=3) (by unfold loc;omega),
      cycle (i:=loc g n i+2+2) (j:=4) (by unfold loc;omega)]
  simp only [change,if_pos rfl,if_neg (show loc g n i+2+1≠loc g n i+2 by omega),
      if_pos (show loc g n i+2+1=loc g n i+3 by omega),
      if_neg (show loc g n i+2+2≠loc g n i+2 by omega),
      if_neg (show loc g n i+2+2≠loc g n i+3 by omega)]
  rw [mark,Stream.mark]
  cases (p i).1 <;> cases (p i).2 <;> rfl

theorem clear (e : Leading (mark p) i) (v : 2≤g) (u : s<loc g n i+2) :
    board g n p s=stock s := by
  suffices k : (List.range n).any (fun j => change (loc g n j) (p j) s)=false by
    rw [board,k,Bool.xor_false]
  rw [List.any_eq_false]
  intro j _
  by_cases f : j<i
  · have b : (p j).1=false ∧ (p j).2=true := by
      simpa [mark,Stream.mark] using e j f
    simp [change,b]
  have r : loc g n i≤loc g n j := by
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|l
    · omega
    have := sep g n l;omega
  rw [change,if_neg (by omega),if_neg (by omega)]
  decide

theorem launch (h : Base x (d+2)) :
    At (run x 4) d (result x (d+2)) := by
  refine ⟨?_,h.output⟩
  intro j l
  rw [h.aperture l]
  exact cycle (by omega)

theorem openSlot (e : i<n) (v : 2≤g) (u : Leading (mark p) i) :
    At (run (board g n p) 4) (loc g n i) (mark p i) := by
  rw [←gates p e v]
  apply launch
  intro j l
  rw [clear u v l]
  exact cycle (by unfold loc;omega)

theorem plain (w : ∀i<n,mark p i=false) (g : Nat) : board g n p=stock := by
  funext j
  have k : (List.range n).any (fun i => change (loc g n i) (p i) j)=false := by
    rw [List.any_eq_false]
    intro i l
    have b : (p i).1=false ∧ (p i).2=true := by
      simpa [mark,Stream.mark] using w i (List.mem_range.mp l)
    simp [change,b]
  rw [board,k,Bool.xor_false]

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
