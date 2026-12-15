import Rule30.ForwardLoomOffsetOrder

/-! The common contact falls after the last transparent pass
and before the first possible mark, even off the two diagonals. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Depth (Walk)

theorem extra (b c : Bool) : ∃ r : Line,1≤r.length ∧ Pass 0 [some b,some c] 0 r False := by
  cases b
  · exact ⟨[some false,some c],by simp,
      app ((check 0 [some false]).iff (by decide +kernel)) (Lift.copies (some c))⟩
  exact ⟨[some c],by simp,Lift.pair (some c)⟩

variable (d m n : Nat) (b : Bool)

theorem extended :
    let xs := fields m n
    let i := Select.index d xs
    ∃ u,7*(xs.length+4)≤u.length+7 ∧ 0<u.length ∧
      Walk (CTS.initial program (raw d m n b)) (i+14) (atPhase 0 u) := by
  have a : ∃ c v,Select.rest (fields m n)=some c::v := by
    cases m
    · exact ⟨false,_,rfl⟩
    exact ⟨true,_,rfl⟩
  obtain ⟨c,v,e⟩ := a
  obtain ⟨r,h,g⟩ := extra b c
  have t := congrArg List.length e
  rw [Select.rest,Books.tail,List.length_append,List.length_append,List.length_cons,
    List.length_nil,show Select.lead.length=2 from rfl,List.length_cons] at t
  dsimp only
  refine ⟨stream v++stream r,by rw [List.length_append,lineSize,lineSize];omega,
    by rw [List.length_append,lineSize];omega,?_⟩
  apply (Select.complete d (fields m n) b).compose
  rw [Select.payload,e]
  have y := Walk.sweep g (stream v)
  rw [lineSize,←stream_append] at y
  exact y

theorem lower :
    elapsed program (raw d m n b) (Select.base d (fields m n))<
      Select.age d (central (m+n)) := by
  have a := (Focus.Path.reaches (p:=program) (w:=Select.raw d (fields m n) b)
    (k:=Select.base d (fields m n)) (fun j g => (Select.path d (fields m n) b).live j
     (by unfold Select.index;omega))).2
  rw [state,←At,(Select.ready d (fields m n) b).1] at a
  have e := Select.arrival d (central (m+n))
  have u := (Select.lower d (fields m n)).1
  rw [dimensions] at u
  apply order a e
  · rw [Select.length,representative];omega
  change Select.base d (fields m n)+(stream (Select.line (fields m n) b)).length<_
  rw [(tapeSize ..).2,(tapeSize ..).1,(alignment d m n).1,(alignment d m n).2];omega

theorem upper :
    let xs := fields m n
    let i := Select.index d xs+14
    let w := raw d m n b
    elapsed program w i>Select.age d (central (m+n)) ∧
      ∀ j<i,¬Mark (state program w j) := by
  dsimp only
  obtain ⟨v,h,l,a⟩ := extended d m n b
  refine ⟨?_,a.2⟩
  have e := (Focus.Path.reaches (p:=program) (w:=raw d m n b)
    (a.live (by exact List.ne_nil_of_length_pos l))).2
  rw [state,←At,a.1] at e
  apply order (Select.arrival d (central (m+n))) e
  · have u := (Select.lower d (fields m n)).1
    rw [dimensions] at u
    rw [length,(alignment d m n).1];omega
  change _ < Select.index d (fields m n)+14+v.length
  rw [(tapeSize ..).1,(alignment d m n).1,(alignment d m n).2,Select.index];omega

end Rule30.SparseTag.Offset
