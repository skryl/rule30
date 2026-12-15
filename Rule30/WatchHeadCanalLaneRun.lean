import Rule30.WatchHeadCanalLaneTaps

/-! The same two-appendant queue as Seed. The passive reader uses
ordinary raw commands at its chosen period. Neither the receiver
nor the positive or negative trajectory consults that reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Fast (Clock)
open Dock.Seed (prog goal source Command legal generation marked10)

variable (m n : Nat)

theorem period : (live m n).P=P m := rfl
theorem age : (live m n).E=39 := rfl
theorem initial : (live m n).x=board m n true := rfl

theorem moves :
    let x := live m n
    Command x 0 0 385 true [false] ∧
    Command x 1 385 24 false [true] ∧
    Command x 2 409 3136 true [] ∧
    Command x 3 3545 512 true [] := by
  have h : (live m n).Loaded prog := loaded m n true
  refine ⟨legal h ?_ ?_,legal h ?_ ?_,legal h ?_ ?_,legal h ?_ ?_⟩
  all_goals try rw [age]
  all_goals decide +kernel

theorem route :
    Age.Run prog (live m n) 0 3 3545 ∧ Age.Run prog (live m n) 0 4 4057 := by
  have h : (live m n).Loaded prog := loaded m n true
  obtain ⟨x,y,z,w⟩ := moves m n
  exact ⟨.step (.inr ⟨h,x.2.1⟩) (.step (.inr ⟨h,y.2.1⟩)
      (.step (.inr ⟨h,z.2.1⟩) (.ready _))),
    .step (.inr ⟨h,x.2.1⟩) (.step (.inr ⟨h,y.2.1⟩)
      (.step (.inr ⟨h,z.2.1⟩) (.step (.inr ⟨h,w.2.1⟩) (.ready _))))⟩

theorem command :
    let x := live m n
    x.State (iterateSource CTS.next (source (tape true)) 3) 3545 ∧
    x.Mark 2 1 (x.row 3545) ∧
    x.State (iterateSource CTS.next (source (tape true)) 4) 4057 := by
  have a := (live m n).start (p:=prog) (w:=tape true) rfl
  have h := (route m n).1.endState a
  exact ⟨h,((live m n).mark (p:=goal) h).mp generation.2.2.2.2.2.1,
    (route m n).2.endState a⟩

theorem deletes :
    let y := sender m n false
    Command y 0 0 3 false [false] ∧
    Command y 1 3 24 false [] ∧
    y.State (iterateSource CTS.next (source (tape false)) 2) 27 ∧
    CTS.halted (iterateSource CTS.next (source (tape false)) 2) := by
  have h := loaded m n false
  have k : (sender m n false).E=37 := rfl
  have p : Command (sender m n false) 0 0 3 false [false] :=
    legal h (by rw [k];decide +kernel) (by decide +kernel)
  have q : Command (sender m n false) 1 3 24 false [] :=
    legal h (by rw [k];decide +kernel) (by decide +kernel)
  have f : Age.Run prog (sender m n false) 0 2 27 :=
    .step (.inr ⟨h,p.2.1⟩) (.step (.inr ⟨h,q.2.1⟩) (.ready _))
  exact ⟨p,q,f.endState ((sender m n false).start (p:=prog) (w:=tape false) rfl),rfl⟩

theorem target (b : Bool) : Dock.Seed.marked (tape b) ↔ b=true := by
  cases b
  · apply iff_of_false _ (by decide)
    rintro ⟨k,h⟩
    match k with
    | 0 => exact Bool.false_ne_true (Option.some.inj h.2)
    | 1 => exact Bool.false_ne_true (Option.some.inj h.2)
    | k+2 =>
      rw [show k+2=2+k by omega,Latch.Scan.add] at h
      exact Queue.silent (p:=goal) (c:=iterateSource CTS.next (source (tape false)) 2) rfl k h
  exact iff_of_true marked10 rfl

theorem passed :
    let x := live m n
    x.parse (x.row 385) 3 [false,true]=true ∧
    x.parse (x.row 257) 3 [false,false]=true ∧
    x.parse (x.row 409) 6 [true]=true ∧
    x.parse (x.row 281) 6 [false]=true ∧
    (∀ i, Rightmost (frame (x.row 385) i) (frame (x.row 257) i) (x.tap 7)) := by
  intro x
  have v : x.E+257=launch 3 [false,false] := by rw [show x.E=39 from rfl];decide +kernel
  have u : x.E+281=launch 6 [false] := by rw [show x.E=39 from rfl];decide +kernel
  obtain ⟨_,y,z,_⟩ := moves m n
  exact ⟨y.1,(x.parsed v ..).mpr ⟨rfl,rfl⟩,z.1,(x.parsed u ..).mpr ⟨rfl,rfl⟩,
    fun _ => Ruler.front (x.front 257 7) _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
