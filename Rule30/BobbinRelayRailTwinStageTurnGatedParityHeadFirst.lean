import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadEntry

/-!
First local packets on a full program and on the unbounded two-count orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option maxHeartbeats 700000
variable {x : Tape} {d n r k N i j : Nat} {b c : Bool}
  {y : Row} {a : Int} {f : Program}

theorem acquire (l : 2≤n) (u : odd d=false) (h : Covered x n false d)
    (s : drop (steps x d) n=strip false)
    (t : trace (steps (steps x d) (15*r)) n (15*r)=past pulse (15*r))
    (m : Future (steps (steps x d) (15*r)) n (lead c))
    (w : ∀t,Frame (steps x t) n (odd t) (Rule30.run y t) (↑t+a)) :
    let v := d+15*r+28
    First y v (↑v+a-↑(front (odd r))) (odd r) c := by
  obtain ⟨g,q⟩ := strips l s t m
  have z : Covered x n false (d+15*r+28) := by
    rw [Nat.add_assoc]
    apply combine h
    rw [u]
    exact g
  dsimp only
  refine ⟨detected q ?_,?_⟩
  · rw [←steps_add x d,←steps_add]
    have p := w (d+15*r+28)
    rw [odd_add,odd_add,u,odd_mul,Bool.false_xor,show odd 28=false from rfl,
      Bool.xor_false] at p
    exact p
  intro t v
  have p : clear (steps x t) n (false ^^ odd t) := @z t v
  rw [Bool.false_xor] at p
  exact p (w t)

theorem one (l : 2≤n) (p : n%2=0) (e : drop x n=raw)
    (h : Primed (steps x 4) n pulse (15*r) (lead c)) :
    First (RingScan.row x) (4+15*r+28) (↑(4+15*r+28) + -↑n - ↑(front (odd r))) (odd r) c := by
  have d : drop (steps x 4) n=strip false := by
    rw [Repeat.before,h.incoming,e,start]
  apply acquire (d:=4) (n:=n) (r:=r) (y:=RingScan.row x) (x:=x) (a:= -↑n)
    l rfl (compact l e h.incoming) d h.train h.mark
  intro t
  refine ⟨?_,?_⟩
  · unfold odd
    by_cases g : t%2=1 <;> simp [g] <;> omega
  intro i
  rw [show (↑t:Int)+ -↑n-↑i=↑t-↑(n+i) by omega]
  exact actual x t (n+i)

theorem program (l : Legal ⟨0,b⟩ f k) :
    let r := count b f k
    let t := time r+28
    First (Parity.initial b f k) t (↑t-↑(cut k)-↑(front (odd r)))
      (odd r) (result b f k).b := by
  have e : drop (Parity.source b f k) (cut k)=raw := by rw [Parity.source,Rec.tail]
  have t := one (by unfold cut;omega : 2≤cut k) (by unfold cut;omega) e (port l)
  simpa only [Parity.initial,time,Int.sub_eq_add_neg] using t

theorem rear {B : Nat} (s : Reread.Ready x n (B+i) j b (Recovery.stock c)) :
    let r := 52+B+credit i j+9
    let t := 28+15*r+28
    First (Double.config x n) t (↑t-908-↑(front (odd r))) (odd r) c := by
  obtain ⟨h,d⟩ := s.across
  have w : ∀t,Frame (steps x t) (n+1315) (odd t) (Rule30.run (Double.config x n) t) (↑t + -908) := by
    intro t
    refine ⟨?_,?_⟩
    · unfold odd
      by_cases e : t%2=1 <;> simp [e] <;> omega
    intro i
    exact east x n t i
  have a := acquire (c:=c) (d:=28) (n:=n+1315) (r:=52+B+credit i j+9) (y:=Double.config x n)
    (x:=x) (a:= -908) (by omega) rfl (double s) d h.forward.train h.forward.mark w
  simpa only [Int.sub_eq_add_neg] using a

theorem two (u : i≤N) (v : j≤N) (c : Bool) :
    let r := pulses N i j
    let t := 28+15*r+28
    First (Recovery.initial N i j c) t (↑t-908-↑(front (odd r))) (odd r) c := by
  simpa only [Recovery.initial,pulses] using rear (Recovery.ready u v c)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
