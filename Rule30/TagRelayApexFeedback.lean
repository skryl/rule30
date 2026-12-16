import Rule30.TagRelayApexGuardianFlight

/-! A complete physical loss steers the next phase through message
six. No assumption that this agrees with the undamaged return. -/
namespace Rule30.TagRelay.Apex.Sustain
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Guardian (Mode pass nick blank)

abbrev Faults := Nat → Mode

def arriving (i : Nibble) (a : Mode) : Nibble :=
  if i=5 ∧ a=.blank then 6 else i

end Rule30.TagRelay.Apex.Sustain

namespace Rule30.TagRelay.Apex.Feedback
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Guardian (Mode pass nick blank)
open Sustain (arriving Faults)

structure Loop where
  finish : Finish
  k : Nat
  ok : k≤15

namespace Loop

def program (L : Loop) : Stream.Program := fun _ => L.finish.command L.k
def visit (L : Loop) := period L.k
def tape (L : Loop) := Stream.tape L.program 0
def state (L : Loop) (e : Faults) (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => phase (L.finish.state (arriving (state L e i n) (e n))) L.k
def Prepared (L : Loop) (x : Row) (i : Nibble) := Ready x L.tape i

variable (L : Loop) {x : Row} {i : Nibble}

theorem repeats (n : Nat) : Echo.Repeats L.program n := fun _ => rfl

theorem clock (n : Nat) : Stream.clock L.program n=L.visit*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

theorem encoding (choose : List Bool → Nibble) :
    ∃e : Encoding,∀w,L.Prepared (e.row w) (choose w) :=
  (L.repeats 1).encoding (by decide) choose

theorem launch (g : L.Prepared x i) : Ready x (L.finish.issue L.k L.tape) i := by
  have h := Stream.installed L.program 0
  rw [(L.repeats 1).tape] at h
  exact ⟨g.base.trans h,g.word⟩

theorem unchanged (g : L.Prepared x i) (a : Mode) (p : i≠5) :
    Guardian.clear a (run x 2066)=run x 2066 := by
  cases a
  · exact pass _
  · rw [nick]
    exact Loss.unchanged (r:=reader) (y:=L.finish.west (carry L.k L.tape))
      (L.launch g) (far L.k) p
  rw [blank]
  exact Loss.Blank.unchanged (r:=reader) (y:=L.finish.west (carry L.k L.tape))
    (L.launch g) (far L.k) p

theorem returned (g : L.Prepared x i) (a : Mode) :
    L.Prepared (run (Guardian.clear a (run x 2066)) (Loss.remaining L.k))
      (phase (L.finish.state (arriving i a)) L.k) := by
  have z := L.launch g
  by_cases p : i=5
  · subst i
    cases a
    · rw [pass,←run_add,Loss.time]
      exact L.finish.returned (k:=L.k) (y:=L.tape) z
    · rw [nick]
      exact Loss.returned L.finish (k:=L.k) (y:=L.tape) z
    rw [blank]
    exact Loss.Blank.returned L.finish (k:=L.k) (y:=L.tape) z
  rw [L.unchanged g a p,←run_add,Loss.time,arriving,if_neg (by simp [p])]
  exact L.finish.returned (k:=L.k) (y:=L.tape) z

theorem incoming (g : L.Prepared x i) (a : Mode) :
    Rule30.Packet.Has (HiddenTile.Fir.view
      (run (Guardian.clear a (run x 2066)) (1456+10*distance L.k)) (↑(distance L.k)-1182))
      0 38 (Apex.message (arriving i a)) := by
  have z := L.launch g
  have d : 2066+(1456+10*distance L.k)=3522+10*distance L.k := by omega
  by_cases p : i=5
  · subst i
    cases a
    · rw [pass,←run_add,d]
      exact (message_at (y:=L.finish.west (carry L.k L.tape)) z (far L.k)).2
    · rw [nick]
      exact (Loss.message_at (y:=L.finish.west (carry L.k L.tape)) z (far L.k)).2
    rw [blank]
    exact (Loss.Blank.message_at (y:=L.finish.west (carry L.k L.tape)) z (far L.k)).2
  rw [L.unchanged g a p,←run_add,d,arriving,if_neg (by simp [p])]
  exact (message_at (y:=L.finish.west (carry L.k L.tape)) z (far L.k)).2

end Loop
end Rule30.TagRelay.Apex.Feedback
