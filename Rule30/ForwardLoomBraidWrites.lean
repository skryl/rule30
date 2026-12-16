import Rule30.ForwardLoomBraidAlarm

/-! The arbitrary right continuation is permitted at every subsequent
writer contact. Returned includes all four physical cells of 0001. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Watched.Control

variable {Z X : Row} {q d : Bool} {u v : Word} {n : Nat}
variable (h : Joined Z d (u++v)) (p : Rejoin.Trail d u q n)
include h p

theorem Joined.near (t : Nat) : ∃x,Holds x (!q) ∧
    LeftOf (run Z (20*u.length)) (machine v x) (13+↑t) := by
  obtain ⟨y,g,l⟩ := fill h (routeOK d).2.2 (20*u.length+t)
  obtain ⟨x,i,r⟩ := p.resume g
  refine ⟨x,i,?_⟩
  have z := l.propagate (20*u.length)
  rw [show (13:Int)+↑(20*u.length+t:Nat)-↑(20*u.length:Nat)=13+↑t by omega,(r v).eq] at z
  exact z

theorem Joined.visit :
    let Y := run Z (20*u.length+4)
    Y 0=arg v ∧ Y 1=false ∧ Y 2=q ∧
      Seam.optional Y=issued (Seam.after (Rejoin.source d (u++v)) (4*(63+u.length))) ∧
      run Y 1 1=(arg v ^^ q) := by
  obtain ⟨x,e,r⟩ := h.near p 4
  obtain ⟨y,g,t⟩ := lock v x q e
  rw [behind] at t
  have z := r.propagate 4
  rw [←run_add,t.eq] at z
  dsimp only
  rw [Rejoin.source,Rejoin.raw,←List.append_assoc,
    show 4*(63+u.length)=4*(Rejoin.lead d++u).length by
      rw [List.length_append,Rejoin.length],raw_issue,Seam.optional,
    z 0 (by omega),z 1 (by omega),z 2 (by omega),z.propagate 1 1 (by omega)]
  exact meets g (stay v) (arg v)

omit h

theorem Joined.writes (a : Joined X d (u++true::v)) (e : q=true) :
    let s := Rejoin.source d (u++true::v)
    let t := Rejoin.tagTime d u (true::v) n
    let Y := run X (20*u.length+20)
    returned Y=Seam.loop ∧ returned Y=issued (Seam.after s (t+1)) ∧
      Seam.after s (t+4)=entry true v (n+1) := by
  subst q
  obtain ⟨x,g,r⟩ := a.near p 20
  obtain ⟨y,b,k⟩ := lock (true::v) x true g
  obtain ⟨z,_,_,c,m⟩ := enabled (script v) b (sensor v)
  have o := (p.generated v).2.2.2
  have j := r.propagate 20
  rw [←run_add] at j
  dsimp only
  have r' : returned (run X (20*u.length+20))=Seam.loop := by
    have r'' : returned (run (machine (true::v) x) 20)=Seam.loop := by
      rw [show (20:Nat)=4+16 from rfl,run_add,k.eq,restBits,c.eq,m]
    rw [returned,j 0 (by omega),j 1 (by omega),j 2 (by omega),j 3 (by omega)]
    exact r''
  rw [o,combine,(p.arrive _).1,r']
  exact ⟨rfl,rfl,(occupied v n).same⟩

end Rule30.ForwardLoom.Braid.Intake
