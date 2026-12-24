import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDual

/-!
The complete signed read on two physical rays. The first low gives an
unbounded magnitude. An adjacent terminal bit has the information lost
when zero and one payments were merged by that magnitude.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap)

variable {M : Machine} {G i n : Nat} {x : Row}

def date (G d a r k n : Nat) :=
  slope G d a*k + offset G d a r + d*n

def revision (G d i : Nat) :=
  Tag.Return.start G (step d*i+1)+G+lag d (i%d)

theorem coordinate (h : Room M G) (x : Row) (i a n : Nat) :
    tap x (probe G M.d a (i%M.d) i n)=
      Flow.probe x (stock M G) (revision G M.d i) (date G M.d a (i%M.d) i n) ∧
    tap x (flag G M.d a (i%M.d) i n)=
      Flow.sign x (stock M G) (revision G M.d i) (date G M.d a (i%M.d) i n) := by
  obtain ⟨u,v⟩ := Tag.Return.Needle.vacant (room h.1) (width M)
    (step M.d*i+1) _ (phase h i)
  dsimp only [tap,probe,flag,watch,second,output,Flow.Paths.join,Tag.Return.Needle.entry,
    Tag.Return.Needle.slab,Tag.Return.Needle.stamp,Flow.probe,Flow.sign,revision,stock,date]
  rw [u,v]
  constructor <;> congr 1 <;> omega

theorem center (h : Room M G) (i : Nat) :
    let z := revision G M.d i
    let w := stock M G
    let r := Flow.state w 0 z
    (r != 0)=sign M i ∧ credit (factor G*i+Flow.earned w 0 z) r =
      date G M.d (line M i).a (i%M.d) i (count M i) := by
  have u := physical h.1 (step M.d*i+1) (phase h i)
  dsimp only at u
  dsimp only [revision]
  rw [u.1,u.2,←Nat.add_assoc (factor G*i),slot]
  have b := bill (Nat.mod_lt i M.pos) (line M i).b (factor G*i+G*(step M.d*i+1))
  dsimp only at b
  have e := debit h.1 i
  rw [slot,←Nat.add_assoc (factor G*i)] at e
  refine ⟨b.1,?_⟩
  rw [payment,b.2,date,count,Nat.mul_add M.d (M.next i)]
  rw [payment] at e
  omega

theorem raw (h : Room M G) (f : Live x M G i) :
    (∀n≤count M i,tap x (probe G M.d (line M i).a (i%M.d) i n)=(n != count M i)) ∧
    tap x (flag G M.d (line M i).a (i%M.d) i (count M i))=sign M i := by
  obtain ⟨u,m,B,v,rfl⟩ := f
  obtain ⟨_,a,b⟩ := Flow.screen v (stock M G) (revision G M.d i)
  obtain ⟨l,s⟩ := center h i
  rw [s] at a
  rw [s,l] at b
  constructor
  · intro n t
    have m₁ := Nat.mul_le_mul_left M.d t
    rw [(coordinate h _ i _ n).1,a _ (by unfold date;omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,date]
    by_cases e : n=count M i
    · rw [e];simp
    have := Nat.mul_lt_mul_of_pos_left (show n<count M i by omega) M.pos
    omega
  rw [(coordinate h _ i _ _).2]
  exact b

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
