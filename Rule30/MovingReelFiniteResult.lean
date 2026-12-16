import Rule30.MovingReelFiniteEncoding

/-! Exactly r+1 accepted reports on exhaustion, with a missed delivery before each one. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

variable (n r : Nat) (v : Bool)
def start := (encoding (2*r+1)).row (source n v)
def runup := lead ((dock n (2*r+1)).time+24) (dock n (2*r+1)).m
def date (j : Nat) := runup n r+speed*j+13
def report (j : Nat) := runup n r+14969+26734*j

theorem actual : (gauge n (2*r+1) v).x=start n r v := by
  simp only [gauge,start,installed]

theorem hits (t : Nat) :
    let e := v=false ∧ ∃ j≤r,t=report n r j
    (Short.token.fires (run (start n r v) t) ↔ e) ∧ (Short.hit (start n r v) t ↔ e) := by
  rw [start,installed]
  have h := signal _ (2*r+1) v (far n (2*r+1)) t
  have u : event (dock n (2*r+1)) (2*r+1) t ↔ ∃ j≤r,t=report n r j := by
    unfold event report runup
    refine exists_congr fun j => ?_
    omega
  rw [u] at h;exact h

theorem pair (j : Nat) (l : j≤r) :
    let x := start n r false
    let a := run x (date n r (2*j))
    let b := run x (date n r (2*j+1))
    Packet.Has a 3 4 3 ∧ Packet.Has b 3 4 3 ∧ a 2=true ∧ b 2=false ∧
    ¬Short.token.fires (run x (date n r (2*j)+1589)) ∧
    Short.token.fires (run x (date n r (2*j+1)+1589)) := by
  have u := packet (dock n (2*r+1)) (2*r+1) false (2*j) (by omega)
  have w := packet (dock n (2*r+1)) (2*r+1) false (2*j+1) (by omega)
  dsimp only at u w ⊢
  rw [show 2*j%2=0 by omega] at u
  rw [show (2*j+1)%2=1 by omega] at w
  have y : start n r false=seed (dock n (2*r+1)) (2*r+1) false := installed _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [y];exact u.2
  · rw [y];exact w.2
  · rw [y];exact u.1
  · rw [y];exact w.1
  · intro h
    obtain ⟨_,i,_,e⟩ := (hits n r false _).1.mp h
    unfold date speed report at e;omega
  exact (hits n r false _).1.mpr ⟨rfl,j,l,by unfold date speed report;omega⟩

theorem exactSignal :
    (Short.token.eventually (start n r v) ↔ Halts CTS.next CTS.halted (Bridge.first n v)) ∧
    (Short.token.eventually (start n r v) ↔ Halts CTS.next Copper.Flag.detected (Bridge.first n v)) ∧
    ((∃t,Short.hit (start n r v) t) ↔ Halts CTS.next CTS.halted (Bridge.first n v)) := by
  have e : Short.token.eventually (start n r v) ↔ v=false := by
    constructor
    · rintro ⟨t,h⟩
      exact ((hits n r v _).1.mp h).1
    intro h
    exact ⟨_,(hits n r v _).1.mpr ⟨h,0,Nat.zero_le _,rfl⟩⟩
  have z : Short.token.eventually (start n r v) ↔ Copper.Duo.active v true := by
    rw [e,Copper.Duo.active,Bool.and_true]
  obtain ⟨a,b⟩ := Copper.Fuse.outcome n v true
  have u : (∃t,Short.hit (start n r v) t) ↔ Short.token.eventually (start n r v) :=
    exists_congr fun t => (hits n r v t).2.trans (hits n r v t).1.symm
  exact ⟨z.trans a.symm,z.trans b.symm,u.trans (z.trans a.symm)⟩

end Finite
end Retry
end Rule30.MovingReel
