import Rule30.Quad.GliderLampRoute

/-! Exact time trace of one physical site of the FastReturn runway.
In the final ten ticks, only two prescribed bits are needed. -/
namespace Rule30.Quad.Glider.Lamp
open FastReturn ReturnMemory
open Ruler (frame)
open Packet

variable {x : Row} {m h d t : Nat} {b : Bool}

private theorem advanceTo (p : Ready (run x h) m b) (i : Nat) (e : i≤m) :
    Ready (run x (h+10*i)) (m-i) b := by
  induction i with
  | zero => simpa using p
  | succ i ih =>
    have u := ih (by omega)
    rw [show m-i=m-(i+1)+1 by omega] at u
    rw [show h+10*(i+1)=h+10*i+10 by omega,run_add]
    exact u.next

theorem late (p : Ready (run x h) m b) (e : h+10*m≤t) :
    run x t 1=Latched.read (Latched.answer b) (t-(h+10*m)) := by
  have u := advanceTo p m (by omega)
  rw [Nat.sub_self] at u
  have a : In (run x (h+10*m)) 0 b := by simpa using u.data
  have g : Motion.Left (run x (h+10*m)) 0 destination := by simpa [rail] using u.left
  have r := ((a.landed g).run (t-(h+10*m))).sample
  rwa [←run_add,Nat.add_sub_of_le e] at r

private theorem near (u : Ready x 1 b) :
    run x 3 1=true ∧ run x 4 1=true := by
  have cert : ∀ i : Fin 9,FastReturn.rail destination 1 (9-i.val)=(461:Nat).testBit i.val := by
    decide +kernel
  have pack : Has x (-3) 9 461 := by
    intro i e
    rw [show -3+↑i=6*↑(1:Nat)-↑(9-i:Nat) by omega,u.left]
    exact (cert ⟨i,e⟩).symm
  have t := after pack 3 (m:=3) (by decide) 1 (by decide)
  have s := after pack 4 (m:=1) (by decide) 0 (by decide)
  exact ⟨t.symm,s.symm⟩

theorem pair (p : Ready (run x h) m b) (e : 0<m)
    (a : t+7=h+10*m ∨ t+6=h+10*m) : run x t 1=true := by
  have u := advanceTo p (m-1) (by omega)
  rw [show m-(m-1)=1 by omega] at u
  obtain ⟨r,s⟩ := near u
  rw [←run_add] at r s
  rcases a with a|a
  · rwa [show t=h+10*(m-1)+3 by omega]
  rwa [show t=h+10*(m-1)+4 by omega]

/-- Here s measures time remaining until landing. -/
def pre (s : Nat) :=
  if 460<s then ether (9*s-7)
  else column (6*((s-1)/10)-1) (10*((s-1)/10+1)-s)

private theorem stripOne (p : Ready (run x (t+d)) (m+1) b) (e : 105+16*d≤6*m-1) :
    run x t 1=ether (9*(10*(m+1)+d)-7) := by
  have u := p.strip
  rw [run_add] at u
  have s := u.past (6*m-1) e (by omega)
  rw [show 6*(m:Int)-↑(6*m-1:Nat)=1 by omega] at s
  rw [s,ether,ether]
  congr 1
  omega

theorem early (p : Ready (run x h) m b) (room : 3*h+46≤m)
    (e : t+11≤h+10*m) :
    run x t 1=pre (h+10*m-t) := by
  by_cases l : t<h
  · rw [show h=t+(h-t) by omega,show m=m-1+1 by omega] at p
    have g := stripOne p (by omega)
    by_cases far : 460<h+10*m-t
    · rw [g,pre,if_pos far,show 10*(m-1+1)+(h-t)=h+10*m-t by omega]
    omega
  let i := (t-h)/10
  let r := m-i-1
  let d := t-(h+10*i)
  have hd : d<10 := by unfold d i;omega
  have hr : 1≤r := by unfold r i;omega
  have u := advanceTo p i (by unfold i;omega)
  rw [show m-i=r+1 by omega] at u
  have t0 : t=h+10*i+d := by unfold d i;omega
  have eq : h+10*m-t=10*(r+1)-d := by omega
  by_cases far : 460<h+10*m-t
  · have z := u.next
    rw [←run_add,show h+10*i+10=t+(10-d) by omega,show r=r-1+1 by omega] at z
    have g := stripOne z (by omega)
    rw [g,pre,if_pos far,show 10*(r-1+1)+(10-d)=h+10*m-t by omega]
  have w := FastReturn.trace u.data u.left hd
  have g := w (6*r-1)
  rw [←run_add,←t0,show (6:Int)*↑(r+1:Nat)-6-↑(6*r-1:Nat)=1 by omega,
    (FastReturn.wave r d hd) _ (by omega)] at g
  rw [g,pre,if_neg far,show (h+10*m-t-1)/10=r by omega,
    show 10*(r+1)-(h+10*m-t)=d by omega]

end Rule30.Quad.Glider.Lamp
