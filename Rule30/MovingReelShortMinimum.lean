import Rule30.MovingReelShortCopies

/-! No test of just ten consecutive samples at this site can distinguish the two executions. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

variable {x y : Row} {a m t : Nat} {v : Bool}

theorem ten (h : Journey x a m v) (g : Journey y a m true)
    (l : 102≤m) (e : m%2=0) (t : Nat) : ∃s,Same x t y s := by
  let u := lead a m+17
  by_cases b : t<lead a m+1120
  · exact ⟨t,firstStretch h g l b⟩
  let k := (t-(u+1103))/speed
  have z : moment u k≤t ∧ t<moment u (k+1) := by unfold k moment speed u;omega
  have p : Operating x u (Retry.initial v) := h.operates e
  have q : Operating y u .quiet := g.operates e
  by_cases c : moment u k+10589≤t
  · refine ⟨t,?_⟩
    intro j
    let r := t-(u+speed*k+11692)+j.val
    have a : r<2788 := by unfold r;unfold moment speed at *;omega
    have f := (listen (p.each k) r a).symm.trans (listen (q.each k) r a)
    rwa [←run_add,←run_add,show u+speed*k+(11692+r)=t+j.val by
      unfold r;unfold moment at c;omega] at f
  let r := t-moment u k
  let d := departure (Retry.table (phase (Retry.initial v) k).readout.tally)
  have a (j : Fin 10) : t+j.val=moment u k+(r+j.val) := by unfold r;omega
  have f (j : Fin 10) : r+j.val≤10598 := by unfold r;omega
  by_cases w : d=0 ∧ r≤486 ∧ 486≤r+9
  · let j : Fin 10 := ⟨486-r,by omega⟩
    obtain ⟨s,xs⟩ := exception g l e j
    refine ⟨s,?_⟩
    intro i
    rw [a,p.listen _ _ (f i)]
    have u := xs i
    rw [show 486-j.val=r by change 486-(486-r)=r;omega] at u
    exact (congrArg (fun x => Nine.beat x (r+i.val)) w.1).trans u
  refine ⟨t,?_⟩
  intro i
  rw [a,p.listen _ _ (f i),q.listen _ _ (f i),phase.quiet]
  have w' : departure (Retry.table Retry.quiet.readout.tally)≠0 := by
    intro eq
    exact (by decide : Retry.quiet≠.ready) ((Retry.active _).mp ((departure.zero _).mp eq))
  exact (outside d w i).trans (outside _ (r:=r) (fun f => w' f.1) i).symm

def reads (x : Row) (t : Nat) (j : Fin 10) := run x (t+j.val) (-948)

theorem lowerBound (n : Nat) (test : (Fin 10 → Bool) → Prop) :
    (∃t,test (reads (Bridge.row n false) t)) → ∃s,test (reads (Bridge.row n true) s) := by
  rintro ⟨t,h⟩
  obtain ⟨s,u⟩ := ten ((Bridge.dock n).passage false) ((Bridge.dock n).passage true)
    (far n) (Bridge.dock n).even t
  exact ⟨s,(congrArg test (show reads (Bridge.row n false) t=reads (Bridge.row n true) s
    from funext u)).mp h⟩

end Short
end Retry
end Rule30.MovingReel
