import Rule30.ForwardLoomRejoinFrame

/-! Real 01 consumption promotes to a new 0001 write behind
the unread train, or issues the marked 11. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

variable {b : Bool} {u : Word} {q : Bool} {n : Nat} (h : Trail b u q n)
include h

theorem Trail.generated (v : Word) :
    let t := tagTime b u (true::v) n
    let s := source b (u++true::v)
    let c := after s t
    let x := run (input b (u++true::v)) (time u+4)
    c.tape.take 2=Seam.optional x ∧ Seam.optional x=Seam.pair ∧
      issued c=[] ∧ issued (after s (t+1))=(if q then Seam.loop else [true,true]) := by
  have a := h.visit (true::v)
  have k := a.2.2.2.1
  rw [source,raw,←List.append_assoc,show 4*(63+u.length)=4*(lead b++u).length by
    rw [List.length_append,length],raw_issue] at k
  dsimp only
  rw [combine,(h.arrive _).1]
  exact ⟨k.symm,k,rfl,issue q (Seam.pad++train v++pile n)⟩

theorem Trail.writes (e : q=true) (v : Word) :
    let t := tagTime b u (true::v) n
    let s := source b (u++true::v)
    let X := run (input b (u++true::v)) (time u+20)
    returned X=Seam.loop ∧ returned X=issued (after s (t+1)) ∧
      after s (t+4)=entry true v (n+1) := by
  subst q
  obtain ⟨x,g,r⟩ := h.near
  obtain ⟨y,d,k⟩ := lock (true::v) x true g
  obtain ⟨z,_,_,a,m⟩ := enabled (script v) d (sensor v)
  have o := (h.generated v).2.2.2
  dsimp only
  rw [o,combine,(h.arrive _).1,run_add,r,show (20:Nat)=4+16 from rfl,
    run_add,k.eq,restBits,a.eq,m]
  exact ⟨rfl,rfl,(occupied v n).same⟩

end Rule30.ForwardLoom.Rejoin
