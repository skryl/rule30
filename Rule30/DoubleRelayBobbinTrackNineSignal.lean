import Rule30.DoubleRelayBobbinTrackNineEntry

/-! An exact sparse raw stream. All three requested command bits agree, all arms pass zero until the terminal high, and there is no dependence on the ignored data order. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

theorem liveResult (e : Word) (m : Nat) : result true e m=full (9+9*extent e m) := by
  rw [result,show emit P true=full 9 from rfl]
  simp only [full,List.replicate_append_replicate]

theorem delayedResult (e : Word) (m : Nat) : result false e m=mixed (9*extent e m+1) := by
  rw [result,mixed,Nat.add_sub_cancel];rfl

theorem live (h : Layout w true e m) : ¬Halts CTS.next CTS.halted (boundary P w) := by
  rintro ⟨t,z⟩
  have a : Alive (false,full (9+9*extent e m)) := ⟨_,rfl,by omega,.inr (by omega)⟩
  apply survives a
  refine ⟨t,?_⟩
  change (iterateSource CTS.next (boundary P (full (9+9*extent e m))) t).tape=[]
  rw [←liveResult,←reached h,←Code.plus,Nat.add_comm,Code.plus]
  exact Timing.sticky z _

theorem warning (h : Layout w false e m) :
    iterateSource CTS.next (boundary P w) (firstDate e m (index e m))=Timing.warning P := by
  have g := formula e m
  rw [firstEmpty] at g
  rw [show firstDate e m (index e m)=entry false e m+(40*(9*extent e m+1)-30) by omega,
    Code.plus,reached h,delayedResult]
  obtain ⟨_,v⟩ := h.power
  exact final v

theorem ends (h : Layout w false e m) : Ends (boundary P w) (firstEmpty e m) :=
  (warn_ends (P:=P) (by decide)).earlier (warning h) (by decide)

theorem decision (h : Layout w b e m) :
    Halts CTS.next CTS.halted (boundary P w) ↔ b=false := by
  cases b
  · exact iff_of_true (ends h).terminal rfl
  exact iff_of_false (live h) (by decide)

theorem keepLow (h : Layout w true e m) (s : Sample d) :
    ¬High (boundary P w) (firstDate e m i+d) := by
  by_cases l : firstDate e m i+d<entry true e m
  · exact before h s l
  let j := firstDate e m i+d-entry true e m
  have q : firstDate e m i+d=entry true e m+2*(j/2) := by
    unfold j entry firstDate at *
    unfold Sample at s
    omega
  rw [High,q,Code.plus,reached h,liveResult]
  exact forever _ _

theorem waitLow (h : Layout w false e m) (s : Sample d) (u : i<index e m) :
    ¬High (boundary P w) (firstDate e m i+d) := by
  by_cases l : firstDate e m i+d<entry false e m
  · exact before h s l
  let j := firstDate e m i+d-entry false e m
  rw [High,show firstDate e m i+d=entry false e m+j by unfold j;omega,
    Code.plus,reached h,delayedResult]
  obtain ⟨k,v⟩ := h.power
  have q := formula e m
  unfold firstEmpty firstDate at q
  exact early (j:=j) (i:=index e m-i) v s (by omega)
    (by unfold j;unfold firstDate at *;omega)

theorem raw (h : Layout w b e m) (s : Sample d) :
    High (boundary P w) (Stride.date P w i+d) ↔ b=false ∧ i=index e m := by
  rw [scheduled h]
  cases b
  · by_cases u : i<index e m
    · exact iff_of_false (waitLow h s u) (by omega)
    by_cases z : i=index e m
    · subst i
      obtain ⟨g,f,k⟩ := warn_triple (warning h)
      refine iff_of_true ?_ ⟨rfl,rfl⟩
      rcases s with rfl|rfl|rfl
      · exact g
      · exact f
      exact k
    refine iff_of_false ?_ (by omega)
    have v := (ends h (firstDate e m i+d)).mpr (by unfold firstEmpty firstDate;omega)
    intro y
    rw [High,v] at y
    cases y
  exact iff_of_false (keepLow h s) (by simp)

end Rule30.DoubleRelay.Bobbin.Track.Nine
