import Rule30.CouplerInterruptAction

/-! Any row with another complete cycle ahead admits a single-site
send and a single-site stop. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

variable {x : Row} {d : Int} {a : Stage} {p : Nat} {ds : List Stage}

private theorem finalLock (l : Lower x d p) (a0 : p%13=9)
    {w m : Nat} (e : 93≤m) (h : Has x (d+1) m w) (u : secures w=true) :
    Locked x (d+82) 7 := by
  rw [secures,Bool.and_eq_true,beq_iff_eq,sleeps,decide_eq_true_eq] at u
  refine ⟨?_,_,u.2,?_⟩
  · have k := (MovingLink.Course.extend (p:=7) 2 (l.phase (by omega))).mpr
    rw [show d+41*↑(2:Nat)=d+82 by omega] at k
    apply k
    have q : ∀ j : Fin 82, line.testBit j.val=ground 7 (81-j.val) := by decide +kernel
    intro i
    have g : i.val<82 := i.isLt
    rw [←q ⟨i.val,g⟩,←u.1,Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and,
       h _ (by omega)]
  intro i hi
  rw [show 2048=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    h _ (by omega)]
  congr 1
  omega

theorem guard_lock (l : Lower x d p) (h : a.holds x d) (u : guard p a ds=true) :
    Off x d ∧ Locked (run x ds.length) (d+82) 7 := by
  induction ds generalizing x p a with
  | nil =>
    rw [guard,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true] at u
    obtain ⟨w,v,y⟩ := h
    have k := finalLock l u.1.1 u.1.2 y (u.2 w v)
    refine ⟨?_,k⟩
    intro j t
    have s := k.forever (j+2) t
    rwa [show d+82-41*↑(j+2:Nat)=d-41*↑j by omega] at s
  | cons z zs ih =>
    rw [guard,Bool.and_eq_true] at u
    obtain ⟨o,c,w⟩ := Stage.advance l h u.1
    have a0 : trace x d p 1 :=
      ⟨fun i hi => by rw [show i=0 by omega];exact ⟨l,o⟩,c⟩
    obtain ⟨s,g⟩ := ih c w u.2
    rw [List.length_cons,show zs.length+1=1+zs.length by omega,run_add]
    exact ⟨a0.off s,g⟩

theorem Continuation.send (h : Continuation x d) :
    trace (change x d 106) d 0 336 ∧ Pulse (run (change x d 106) 336) d := by
  obtain ⟨l,m⟩ := h.enter reaches
  have g := verified l.2 m sent
  rw [duration] at g
  rw [show 336=2+334 by decide,run_add]
  refine ⟨⟨?_,?_⟩,g.1.2.phase (by decide),g.2⟩
  · intro i hi
    by_cases a : i<2
    · exact l.1 _ a
    rw [show i=2+(i-2) by omega,run_add,←Nat.add_assoc]
    exact g.1.1 _ (by omega)
  rw [run_add]
  exact g.1.2

theorem Continuation.report (h : Continuation x d) (n : Nat) :
    First (change x d 106) (d-41*↑n) (336+129*n) ∧
    Pulse (run (change x d 106) (336+129*n)) (d-41*↑n) :=
  deliver h.send.1 h.send.2 n

theorem Continuation.stop (h : Continuation x d) :
    Off (change x d 95) d ∧ Locked (run (change x d 95) 61) (d+82) 7 := by
  obtain ⟨l,m⟩ := h.enter stops
  have g := guard_lock l.2 m secured
  rw [closedAt] at g
  rw [show 61=2+59 by decide,run_add]
  exact ⟨l.off g.1,g.2⟩

end Interrupt
end Rule30.Coupler
