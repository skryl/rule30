import Rule30.ForwardLoomBooksTrace

/-! Intermediate pulse times and bits expose the accumulated
signed value before every delimiter and at every prior frame. -/
namespace Rule30.ForwardLoom.Books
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

def part (u : Line) := some true::main 2 1 u

theorem extendsPulse (u v : Line) : ∃ d,word (u++v)=part u++d := by
  obtain ⟨d,h⟩ := continuing u v 2 1
  exact ⟨d++pad (u++v),by rw [word,part,h,List.append_assoc,List.cons_append]⟩

theorem measure (u : Line) (b : Bool) :
    (score (part u) b:Int)-↑(limit u.length)=
      ↑b.toNat+2*Balance.signed (value (main 2 1 u) b) (SparseTag.Books.charge u) := by
  have f := tally u b
  rw [word,score,Weave.update,Balance.add,free,Nat.add_zero] at f
  rw [part,score,Weave.update]
  exact f

end Rule30.ForwardLoom.Books

namespace Rule30.SparseTag.Books
open ForwardLoom.Balance (Pulse)
open ForwardLoom.Books (part main extendsPulse)

theorem history (u v : Line) (b : Bool) :
    let s := station (u++v) (age (u++v))
    Pulse (run (start (u++v) (age (u++v)) b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) b) (ForwardLoom.Weave.value (main 2 1 u) b) := by
  dsimp only
  let s := station (u++v) (age (u++v))
  obtain ⟨d,a⟩ := extendsPulse u v
  have h := s.history (entry (u++v) b) (part u) d a
  rw [show s.answer (entry (u++v) b)=b from receives (u++v) b] at h
  exact h

end Rule30.SparseTag.Books
