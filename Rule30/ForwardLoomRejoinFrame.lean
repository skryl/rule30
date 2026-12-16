import Rule30.ForwardLoomRejoinTrail

/-! At each later contact, the raw input and stored phase meet
at the original sites. A vacancy appends nothing and contributes
the same two compulsory zero commands. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

variable {b : Bool} {u : Word} {q : Bool} {n : Nat} (h : Trail b u q n)
include h

theorem Trail.near : ∃x,Holds x (!q) ∧ ∀v,
    run (input b (u++v)) (time u)=machine v x := by
  have g := phase b false
  rw [Bool.xor_false] at g
  obtain ⟨x,e,r⟩ := h.resume g
  exact ⟨x,e,fun v => by rw [time,run_add,(handoff _ _).eq];exact (r _).eq⟩

theorem Trail.visit (v : Word) :
    let X := run (input b (u++v)) (time u+4)
    X 0=arg v ∧ X 1=false ∧ X 2=q ∧
      Seam.optional X=issued (after (source b (u++v)) (4*(63+u.length))) ∧
      run X 1 1=(arg v ^^ q) := by
  obtain ⟨x,e,r⟩ := h.near
  obtain ⟨y,g,t⟩ := lock v x q e
  rw [behind] at t
  dsimp only
  rw [run_add,r,t.eq,source,raw,←List.append_assoc,
    show 4*(63+u.length)=4*(lead b++u).length by rw [List.length_append,length],raw_issue]
  exact meets g (stay v) (arg v)

theorem Trail.edit (c : Bool) (v : Word) :
    changeOne (run (input b (u++c::v)) (time u+5))=
      run (input b (u++(!c)::v)) (time u+5) := by
  obtain ⟨x,e,r⟩ := h.near
  obtain ⟨y,g,t⟩ := toggle e
  rw [run_add,run_add _ (time u),r,r,show (5:Nat)=4+1 from rfl,
    run_add,run_add _ 4,machine,machine,shape,shape,(t _).eq,(t _).eq]
  exact switch g (script v) c

theorem Trail.vacant (v : Word) :
    let X := run (input b (u++false::v)) (time u+4)
    let Y := run X 16
    Seam.optional X=[] ∧ X 2=q ∧ Y 0=false ∧ Y 1=false ∧ Y 2=q ∧
      after (source b (u++false::v)) (tagTime b u (false::v) n+2)=entry (!q) v n := by
  obtain ⟨x,e,r⟩ := h.near
  obtain ⟨y,g,t⟩ := lock (false::v) x q e
  obtain ⟨z,l,a⟩ := idle g (script v)
  have s := meets g (script v) false
  obtain ⟨i,j,_⟩ := bank_data l (script v)
  dsimp only
  rw [combine,(h.arrive _).1,run_add,r,t.eq,restBits]
  exact ⟨s.2.2.2.1,s.2.2.1,by rw [a.eq];exact sensor v,by rw [a.eq];exact i,
    by rw [a.eq];exact j,(Seam.vacant q v n).same⟩

end Rule30.ForwardLoom.Rejoin
