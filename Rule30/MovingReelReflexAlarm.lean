import Rule30.MovingReelReflexRead

/-!
An alarm is two marked highs 77 ticks apart at one fixed station.
It has no frame clock or input size parameter. Its exact possible
start dates are the surviving flagged frames.
-/
namespace Rule30.MovingReel.Reflex
open DoubleRelay.Bobbin.Track (Alphabet)
open HiddenTile.Ivy.Fifo (Word)
open Spool (Frames select)
open Reed (tag stride signals twin)

def alarm (z : Row) := hit z ∧ hit (run z 77)
theorem twins (w : List Slot) (t : Nat) :
    alarm (run (board w) t) ↔ ∃i,twin (w.map late) i ∧ t=77*i+44 := by
  rw [alarm,←run_add,allTimes (ready w),allTimes (ready w)]
  constructor
  · rintro ⟨⟨i,h,q⟩,⟨j,g,u⟩⟩
    rw [show j=i+1 by omega] at g
    exact ⟨i,⟨h,g⟩,q⟩
  rintro ⟨i,⟨h,g⟩,q⟩
  exact ⟨⟨i,h,q⟩,⟨i+1,g,by omega⟩⟩

variable {α : Type} (a : Alphabet α) (flag : α → Bool)

theorem exactTimes (w : Frames α) (t : Nat) :
    alarm (run (row a flag w) t) ↔
      ∃k,t=77*(stride a*k)+44 ∧ tag flag (dual false false w)[k]?.join=true := by
  rw [row,twins,series,secondary]
  constructor
  · rintro ⟨i,h,e⟩
    obtain ⟨k,rfl,d⟩ := (signals a flag _ i).mp h
    exact ⟨k,e,d⟩
  rintro ⟨k,e,d⟩
  exact ⟨_,(signals a flag _ _).mpr ⟨k,rfl,d⟩,e⟩

theorem occurs (w : Frames α) :
    (∃t,alarm (run (row a flag w) t)) ↔ ∃x∈select false (thin false w),flag x=true := by
  rw [←show (dual false false w).filterMap id=select false (thin false w)
    from second false false w]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,e⟩ := (exactTimes a flag w t).mp h
    cases u : (dual false false w)[k]? with
    | none => simp [u,tag] at e
    | some x =>
      cases x with
      | none => simp [u,tag] at e
      | some x =>
        rw [u] at e
        exact ⟨x,List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? u,rfl⟩,e⟩
  rintro ⟨x,l,h⟩
  obtain ⟨s,m,e⟩ := List.mem_filterMap.mp l
  change s=some x at e
  subst s
  obtain ⟨k,d⟩ := List.mem_iff_getElem?.mp m
  exact ⟨_,(exactTimes a flag w _).mpr ⟨k,rfl,by rw [d];exact h⟩⟩

theorem localAlarm {x y : Row} (e : ∀j,(-94:Int)≤j → j≤83 → x j=y j) :
    alarm x ↔ alarm y := by
  have h : ∀j,(-17:Int)≤j → j≤6 → run x 77 j=run y 77 j :=
    fun _ _ _=>light_cone (fun i _ _=>e i (by omega) (by omega))
  rw [alarm,alarm,hit,hit,hit,hit,mark,mark,mark,mark,
    Center.words_equal (x:=x) (y:=y) (b:= -17) (fun i _=>e _ (by omega) (by omega)),
    Center.words_equal (x:=run x 77) (y:=run y 77) (b:= -17)
      (fun i _=>h _ (by omega) (by omega)),e 6 (by decide) (by decide),h 6 (by decide) (by decide)]

end Rule30.MovingReel.Reflex
