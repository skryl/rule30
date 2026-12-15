import Rule30.CompassBellCrestTempoFieldCarryCarolRetained

/-! An incoming Canal packet reconstructs a literal 0110 in a fixed four-site window. These sites never give 0110 on the earlier periodic orbit. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

def pins (b : Int) (x : Row) : Input := (x (b+30),x (b+6),x (b+7),x (b+8))
def read (z : Nat) : Input := (z.testBit 29,z.testBit 5,z.testBit 6,z.testBit 7)
def station (t : Nat) : Stage := (Canal.start::crossing).getD t Canal.start
def seed := 0xc0964c41e974

variable {b : Int} {p t r : Nat} {x : Row} {d : Stage} {ds : List Stage}

theorem midway (a : Lower x b p) (f : d.holds x b) (g : Canal.check p d ds=true) (l : t≤ds.length) :
    Lower (run x t) b (p+t) ∧ ((d::ds).getD t Canal.start).holds (run x t) b := by
  induction t generalizing x p d ds with
  | zero => exact ⟨a,f⟩
  | succ t ih =>
    cases ds with
    | nil => simp at l
    | cons e ds =>
      rw [Canal.check,Bool.and_eq_true] at g
      obtain ⟨_,u,v⟩ := Canal.Stage.advance a f g.1
      have h := ih u v g.2 (by simpa using l)
      rw [show t+1=1+t by omega,run_add,←Nat.add_assoc,show 1+t=t+1 by omega]
      exact h

theorem stage (a : Pulse x (b+41)) (l : t≤129) :
    Lower (run x t) b (12+t) ∧ (station t).holds (run x t) b := by
  have q := midway a.1.west a.ready Canal.crossed (by rw [Canal.width];exact l)
  rwa [show b+41-41=b by omega] at q

theorem low (a : d.holds x b) (l : d.bits<2^d.fixed) : Has x (b+1) d.fixed d.bits := by
  obtain ⟨v,_,h⟩ := a
  intro i u
  have g := h i (by unfold Stage.width;omega)
  rwa [Stage.val,Nat.add_comm,Nat.testBit_two_pow_mul_add _ l,if_pos u] at g

theorem window {z : Nat} (a : Has x (b+1) r z) (l : 30≤r) : pins b x=read z := by
  unfold pins read
  rw [a 29 (by omega),a 5 (by omega),a 6 (by omega),a 7 (by omega)]
  rw [show b+1+↑(29:Nat)=b+30 by omega,show b+1+↑(5:Nat)=b+6 by omega,
    show b+1+↑(6:Nat)=b+7 by omega,show b+1+↑(7:Nat)=b+8 by omega]

theorem missing (a : Lower x (b+41) p) : pins b x≠key := by
  have g : ∀ i : Fin 13,
      (Canal.ground i.val 11,Canal.ground i.val 35,Canal.ground i.val 34,
        Canal.ground i.val 33)≠key := by decide +kernel
  have c := a.phase (u:=p%13) (by omega)
  unfold pins
  rw [show b+30=b+41-↑(11:Nat) by omega,show b+6=b+41-↑(35:Nat) by omega,
    show b+7=b+41-↑(34:Nat) by omega,show b+8=b+41-↑(33:Nat) by omega,
    c,c,c,c]
  exact g ⟨p%13,by omega⟩

theorem down (a : Pulse x (b+41)) :
    Lower (run x 24) b 10 ∧ Has (run x 24) (b+1) 49 seed := by
  obtain ⟨g,f⟩ := stage a (t:=24) (by decide)
  exact ⟨g.phase (by decide),low f (by decide +kernel)⟩

theorem contact (a : Pulse x (b+41)) : pins b (run x 24)=key :=
  (window (down a).2 (by decide)).trans (by decide +kernel)

theorem before (a : Pulse x (b+41)) (l : t<24) : pins b (run x t)≠key := by
  have h : ∀i : Fin 24,
      (station i.val).bits<2^(station i.val).fixed ∧ 30≤(station i.val).fixed ∧
      read (station i.val).bits≠key := by decide +kernel
  obtain ⟨u,v,w⟩ := h ⟨t,l⟩
  rw [window (low (stage a (by omega : t≤129)).2 u) v]
  exact w

end Rule30.ForwardLoom.Rondo
