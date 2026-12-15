import Rule30.ForwardLoomSelectLanguage

/-! Intermediate pulse times and bits expose the accumulated
signed value before every delimiter and at every prior frame. -/
namespace Rule30.ForwardLoom.Select
open Books (feed main pad)
open SparseTag (Line)
open Weave (Script value score)

private theorem followed (u v : Script) (m a : Nat) (b : Bool) :
    feed m a b (u++v)=feed m a b u++v := by
  have h (n : Nat) : Escort.guard n (u++v)=Escort.guard n u++v := by
    induction n with
    | zero => rfl
    | succ n h => rw [Escort.guard,Escort.guard,h];rfl
  rw [feed,feed,h,List.append_assoc]

private theorem continuing (u v : Line) (m a : Nat) :
    ∃ d,main m a (u++v)=main m a u++d := by
  induction u generalizing m a with
  | nil => exact ⟨main m a v,rfl⟩
  | cons b u ih =>
    cases b with
    | none =>
      obtain ⟨d,h⟩ := ih (2*m) m
      exact ⟨d,by rw [List.cons_append,main,main,h,followed]⟩
    | some b =>
      obtain ⟨d,h⟩ := ih (2*m) a
      cases b
      · exact ⟨d,by rw [List.cons_append,main,main,h,←List.cons_append,followed]⟩
      exact ⟨d,by rw [List.cons_append,main,main,h,followed]⟩

def part (u : Line) := header++main 4 1 u

theorem extendsPulse (u v : Line) : ∃ d,word (u++v)=part u++d := by
  obtain ⟨d,h⟩ := continuing u v 4 1
  exact ⟨d++pad (u++v),by rw [word,part,h,List.append_assoc,List.append_assoc]⟩

theorem measure (u : Line) (b : Bool) :
    (score (part u) b:Int)-↑(limit u.length)=
      2*Balance.signed (value (main 4 1 u) b) (SparseTag.Select.charge u b) := by
  have f := tally u b
  rw [word,Balance.add,Balance.add,Books.free,Nat.add_zero] at f
  rw [part,Balance.add]
  exact f

open Weave (trials)
open Scale (flips)

theorem shape (xs : Line) :
    trials (word xs)=4*Books.total 4 xs.length+4 ∧ flips (word xs)=xs.length := by
  have f (u v : Script) : trials (u++v)=trials u+trials v ∧
      flips (u++v)=flips u+flips v := by
    induction u with
    | nil => simp [trials,flips]
    | cons x u ih =>
      cases x <;> rw [List.cons_append,trials,trials,flips,flips] <;> omega
  have h := Books.counts (by decide : 1≤4) xs
  rw [word,(f ..).1,(f ..).2,(f ..).1,(f ..).2,
    show trials header=4 from rfl,show flips header=0 from rfl]
  omega

end Rule30.ForwardLoom.Select

namespace Rule30.SparseTag.Select
open ForwardLoom.Balance (Pulse)
open ForwardLoom.Select (part extendsPulse)
open ForwardLoom.Books (main)

theorem history (d : Nat) (u v : Line) (b : Bool) :
    let s := station d (u++v)
    Pulse (run (start d (u++v) b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) b) (ForwardLoom.Weave.value (main 4 1 u) b) := by
  dsimp only
  let s := station d (u++v)
  obtain ⟨w,a⟩ := extendsPulse u v
  have h := s.history (entry d (u++v) b) (part u) w a
  rw [show s.answer (entry d (u++v) b)=b from receives d (u++v) b] at h
  exact h

end Rule30.SparseTag.Select
