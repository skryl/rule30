import Rule30.CompassBellCrestTrainReceiver

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile
open Swap (Same)

variable {a b : Input} {i j : Nat}

theorem sameSlot (e : Same a b i) : slots a i=slots b i := by
  rw [slots,slots,e.height,e.rank]

theorem sameVisit (e : Same a b i) (l : i<a.h) : visit a i=visit b i := by
  rw [aligns l,aligns (a:=b) (show i<b.h by rw [←e.height];exact l),sameSlot e]

theorem sameAddress (e : Same a b i) (l : i<a.h) :
    spot a i=spot b i := by rw [spot,spot,sameVisit e l,e.height]

theorem sameDate (e : Same a b i) (l : i<a.h) :
    tick a.h (visit a i)=tick b.h (visit b i) := by rw [sameVisit e l,e.height]

theorem sameFuture (e : Same a b i) (l : i≤j) :
    ∃ v, past a j=past a i++v ∧ past b j=past b i++v := by
  induction j with
  | zero => rw [show i=0 by omega];exact ⟨[],by simp,by simp⟩
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · have q : i≤j := by omega
      obtain ⟨v,r,s⟩ := ih q
      rw [recurrence,recurrence,r,s,List.append_assoc,List.append_assoc,
        (e.later q).command,e.height]
      exact ⟨_,rfl,rfl⟩
    exact ⟨[],by simp,by simp⟩

theorem sameRest (e : Same a b i) (l : i<a.h) : rest a i=rest b i := by
  obtain ⟨v,r,s⟩ := sameFuture e (Nat.le_of_lt l)
  have h := e.height
  have d := (e.later (Nat.le_of_lt l)).command
  rw [h] at s d
  rw [rest,rest,plan,plan,r,s,List.append_assoc,List.append_assoc,
    slots,slots,←pastSize a,←pastSize b]
  simp only [Nat.add_assoc,List.drop_append,e.rank,h,d]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
