import Rule30.TagRelayApexTrioPilotAlarm
import Rule30.TagRelayApexTagRun

/-! For a periodic source, the ternary command tape has a common
pair of periodic exteriors for every initial phase. The finite
cyclic-tag dictionary is a concrete application. -/
namespace Rule30.TagRelay.Apex.Trio.Pilot
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

theorem periodic {f : Source} {m : Nat} (h : ∀n,f (m+n)=f n) :
    Echo.Repeats (program f) (867*m) := by
  intro n
  rw [program,program,tape,tape,show (867*m+n)/867=m+n/867 by omega,
    show (867*m+n)%867=n%867 by omega,h]

theorem encoding {f : Source} {m : Nat} (h : ∀n,f (m+n)=f n) (p : 0<m)
    (choose : List Bool → Nibble) :
    ∃e : Encoding,∀w,
      (∀n,Ready (run (e.row w) (23072604*n)) (Stream.tape (program f) (867*n))
        (state f (choose w) n)) ∧
      ∀t,event (e.row w) t ↔ ∃n,t=23072604*n+374677 ∧ state f (choose w) n=5 := by
  obtain ⟨e,b⟩ := (periodic h).encoding (by omega) choose
  exact ⟨e,fun w => ⟨landed (b w),alarm (b w)⟩⟩

private theorem tag_cycle (n : Nat) : Tag.move (3+n)=Tag.move n := by
  funext i
  exact congrArg (fun c : Command => c.state i) (Tag.repeats n)

theorem tag_state (i : Nibble) (n : Nat) : state Tag.move i n=Tag.position i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,ih,Tag.next]

theorem tag :
    ∃e : Encoding,∀i,
      (∀n,∃j,Ready (run (e.row (Tag.tape i)) (23072604*n))
        (Stream.tape (program Tag.move) (867*n)) j ∧ Tag.tape j=Tag.reaches i n) ∧
      ∀t,event (e.row (Tag.tape i)) t ↔ ∃n,t=23072604*n+374677 ∧ Tag.reaches i n=[] := by
  obtain ⟨e,h⟩ := encoding tag_cycle (by decide) Tag.choose
  refine ⟨e,fun i => ?_⟩
  have a := h (Tag.tape i)
  simp only [Tag.choose_tape,tag_state] at a
  exact ⟨fun n => ⟨_,a.1 n,(Tag.correct _ _).2⟩,fun t => by
    rw [a.2]
    simp only [Tag.empty]⟩

end Rule30.TagRelay.Apex.Trio.Pilot
