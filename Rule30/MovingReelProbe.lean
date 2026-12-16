import Rule30.MovingReelOutpost

/-! At any chosen handoff a single physical site can be reversed.
Before the receiver is reached, even the complete trace at the
western sensor is independent of the value in transit. -/
namespace Rule30.MovingReel
open CyclicScan
open ForwardLoom.Braid (view view_run)
open Routing.Op (LeftEq)

def PacketAt (x z : Row) (m : Nat) (a v : Bool) :=
  LeftEq (view x (relaySite m)) (conductor m ((arm a).load z)) ∧
  (save v).placed (view x (relaySite m))

def handoff (k : Nat) := 11+4*k

def invertAt (x : Row) (m k : Nat) : Row := fun i =>
  let y := run x (handoff k)
  if i=relaySite (m-k) then !y i else y i

def monitored (x : Row) (m k t : Nat) :=
  if t<handoff k then run x t (-948)
  else run (invertAt x m k) (t-handoff k) (-948)

def Uniform (z : Row) :=
  ∀ x y : Row,∀s : Register,LeftEq x z → s.placed x → LeftEq y z → s.placed y →
    ∀t,run x t (-948)=run y t (-948)

theorem decoder.uniform : Uniform decoder :=
  fun _ _ _ g u h v t => assemble.trace (p:=fun _ => openStep) (k:=0) (m:=1) g u h v t

theorem supply.uniform (p : Program) : Uniform (supply p 0) := by
  intro x y s g u h v t
  exact Station.trace (p:=p) (k:=0) (s:=s) ⟨g,u⟩ ⟨h,v⟩ t

variable {x y z : Row} {s r : Register} {a v b : Bool} {m k t : Nat}

theorem Wired.packet (g : Wired x z m a s) (l : k≤m) :
    PacketAt (run x (handoff k)) z (m-k) a s.answer := g.cross l

theorem Wired.inverted (g : Wired x z m a s) (l : k≤m) :
    PacketAt (invertAt x m k) z (m-k) a (!s.answer) := by
  obtain ⟨u,d⟩ := g.packet l
  have w : view (invertAt x m k) (relaySite (m-k))=
      flipLow (view (run x (handoff k)) (relaySite (m-k))) := by
    funext i
    simp only [view,invertAt,flipLow,show relaySite (m-k)+i=relaySite (m-k) ↔ i=0 by omega]
  rw [PacketAt,w]
  refine ⟨?_,flipLow.contact d⟩
  intro i h
  rw [flipLow,if_neg (by omega),u _ h]

theorem PacketAt.next (g : PacketAt x z (m+1) a v) : PacketAt (run x 4) z m a v := by
  obtain ⟨u,d⟩ := g
  rw [conductor.more] at u
  have q := hop.move (y:=conductor m ((arm a).load z)) u d
  have e : Twin.after (view x (relaySite (m+1))) 4 (-2)=view (run x 4) (relaySite m) := by
    funext i
    rw [Twin.after,view_run,view,view,view]
    congr 1
    unfold relaySite
    omega
  rwa [e] at q

theorem PacketAt.last (g : PacketAt x z 0 a v) :
    LeftEq (run x 8) z ∧ (nandPins a v).placed (run x 8) := by
  have u := arm.move (a:=a) (y:=z) g.1 g.2
  have e : Twin.after (view x (relaySite 0)) 8 (-5)=run x 8 := by
    funext i
    rw [Twin.after,view_run,view,view]
    congr 1
    unfold relaySite
    omega
  rw [e] at u
  exact ⟨u.1,u.2⟩

theorem PacketAt.before (g : PacketAt x z m a v) (h : PacketAt y z m a b) (l : t<8) :
    run x t (-948)=run y t (-948) := by
  apply light_cone
  intro j _ r
  have a' := (g.1.trans h.1.symm) (j-relaySite m) (by unfold relaySite;omega)
  rwa [view,view,show relaySite m+(j-relaySite m)=j by omega] at a'

theorem PacketAt.agree (c : Uniform z) (g : PacketAt x z m a v) (h : PacketAt y z m a b) (l : t<4*m+8 ∨ v=b) :
    run x t (-948)=run y t (-948) := by
  induction m generalizing x y t with
  | zero =>
    by_cases q : t<8
    · exact g.before h q
    have e : v=b := l.resolve_left (by omega)
    subst b
    rw [show t=8+(t-8) by omega,run_add,run_add y]
    exact c _ _ _ g.last.1 g.last.2 h.last.1 h.last.2 _
  | succ m ih =>
    by_cases q : t<8
    · exact g.before h q
    rw [show t=4+(t-4) by omega,run_add,run_add y]
    exact ih g.next h.next (l.imp_left (fun _ => by omega))

end Rule30.MovingReel
