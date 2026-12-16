import Rule30.BobbinLaceGrow

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Both input bits contribute independently to the length of the
first three turns. After those turns only a matching list has no highs. -/
variable (u : Pairs)

def tally (u : Pairs) := (code u).count true
def secondEnd (u : Pairs) := 10*(code u).length+1
def last (u : Pairs) := 11*(code u).length+1+5*tally u

theorem measure (v : Word) : (printed v).length=v.length+4*v.count true := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [printed,List.flatMap_cons,←printed,List.length_append,ih]
    cases b <;> simp [X,List.count_cons] <;> omega

theorem increment (a b : Bool) :
    tally ((a,b)::u)=10*a.toNat+5*b.toNat+tally u := by
  rw [tally,code,List.flatMap_cons,List.append_assoc,←code,List.count_append,←tally]
  cases a <;> cases b <;> rfl

theorem written : line source (start u) (secondEnd u)=printed (code u) :=
  printedAt _

theorem turnTime : stamp (start u) 3=secondEnd u+(code u).length+4*tally u := by
  rw [stamp,start,time,printedAt,measure,tally,secondEnd]; omega

theorem nonempty : line source (start u) (secondEnd u)≠[] := by
  rw [written]
  apply List.ne_nil_of_length_pos
  rw [measure,shape]
  omega

theorem notEarlier (t : Nat) (h : t<stamp (start u) 3) :
    line source (start u) t≠[] := by
  by_cases e : secondEnd u≤t
  · have f : t-secondEnd u<(line source (start u) (secondEnd u)).length := by
      rw [written,measure];rw [turnTime,tally] at h; omega
    have a := (offset (start u) _ [] _ _ (List.append_nil _).symm f).1
    rwa [Nat.add_sub_of_le e] at a
  intro v
  have a := blank _ _ (secondEnd u-t) v
  rw [Nat.add_sub_of_le (by omega)] at a
  exact nonempty u a

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
