import Rule30.ForwardLoomHarvestCode

/-! The pending initial packet corresponds to the ordinary
write at tick 76. Each later slot has its own local visibility
and matching appendant behind all the unread records. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def visit (u : Word) := 108+54*u.length
def second (u : Word) := visit u+22
def third (u : Word) := visit u+26

variable {u : Word} {q : Bool} {n : Nat} (h : Visits u q n)
include h

theorem Visits.station (v : Word) :
    ∃x,low (home (q ^^ orientation v)) x ∧
      Route (Harvest.input (u++v)) (54+27*u.length) (Harvest.scan v x) := by
  induction h generalizing v with
  | nil =>
    obtain ⟨y,a,e,_⟩ := loaded v
    exact ⟨y,a,e⟩
  | @snoc u q n b h e ih =>
    obtain ⟨x,g,t⟩ := ih (b::v)
    obtain ⟨y,m,f⟩ := advance g e
    rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      Nat.mul_succ,←Nat.add_assoc]
    exact ⟨y,m,t.join f⟩

theorem Visits.packet (v : Word) :
    let w := u++v
    let x := run (Harvest.input w) 76
    let S := after (Harvest.source w) (Harvest.readTime w u n)
    returned x=loop ∧
    returned x=issued (after (Harvest.source w) (Harvest.steps w+3)) ∧
    S.tape=records v++returned x++pile n := by
  obtain ⟨_,_,_,a⟩ := loaded (u++v)
  dsimp only
  rw [a,initialIssue,(h.path v).same]
  exact ⟨rfl,rfl,rfl⟩

theorem Visits.emit (c : Bool) (v : Word) :
    let w := u++c::v
    let X := run (Harvest.input w) (second u)
    let s := after (Harvest.source w) (Harvest.readTime w u n)
    Offer X q c ∧ output X=issued (after s 1) := by
  obtain ⟨x,g,t⟩ := h.station (c::v)
  have a := Harvest.offer g
  dsimp only
  rw [second,visit,show 108+54*u.length=2*(54+27*u.length) by omega,run_add,t.eq,(h.path _).same]
  refine ⟨a,a.2.1.trans ?_⟩
  cases c
  · cases q <;> rfl
  exact (issue q (pad++records v++loop++pile n)).symm

theorem Visits.terminal :
    ∃x,low (home (!q)) x ∧
      Route (Harvest.input u) (54+27*u.length) (lane Harvest.terminal x) := by
  obtain ⟨y,g,t⟩ := h.station []
  rw [List.append_nil] at t
  rw [show (q ^^ orientation [])=(!q) by cases q <;> rfl] at g
  exact ⟨y,g,t⟩

omit h

theorem Visits.signal (g : Visits u true n) :
    let Y := Harvest.input u
    let X := run Y (visit u)
    let t := Harvest.readTime u u n
    let s := Harvest.source u
    First s (t+3) ∧
    returned (run Y 76)=(after s t).tape.take 4 ∧
    returned (run X 14)=returned (run Y 76) ∧
    east (run X 22)=returned (run X 14) ∧
    flag (run X 26)=issued (after s (t+3)) ∧
    Strike Y (54+27*u.length+13) ∧ Intervention X := by
  obtain ⟨x,f,e⟩ := g.terminal
  obtain ⟨a,b,j⟩ := Harvest.marked f
  obtain ⟨_,_,_,k⟩ := loaded u
  dsimp only
  rw [visit,show 108+54*u.length=2*(54+27*u.length) by omega,e.eq,
    g.head.2.1,g.head.2.2,k,a,b]
  exact ⟨g.mark,rfl,rfl,rfl,j.packet.2,e.strike j,veto f⟩

theorem Visits.silent (g : Visits u false n) :
    let Y := Harvest.input u
    let X := run Y (visit u)
    let t := Harvest.readTime u u n
    let s := Harvest.source u
    Seam.Safe s ∧ Cycle.Safe Y ∧
    returned (run X 26)=issued (after s (t+3)) ∧
    (∀k,returned (run X (108+(18*k+14)))=issued (after s (t+4*(k+1)+3))) := by
  obtain ⟨x,f,e⟩ := g.terminal
  obtain ⟨r,a,_⟩ := unmarked f
  dsimp only
  rw [visit,show 108+54*u.length=2*(54+27*u.length) by omega,e.eq,
    g.head.2.2,a]
  refine ⟨Harvest.never g.inactive,e.safe r.intact,rfl,fun k => ?_⟩
  exact (r.ordinary k).trans (g.continueAt (k+1)).2.symm

end Rule30.ForwardLoom.Harvest
