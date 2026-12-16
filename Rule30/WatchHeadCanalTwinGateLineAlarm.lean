import Rule30.WatchHeadCanalTwinGateLineTravel

/-! Both the first spatial pair and the first missed beat have
absolute dates. All earlier samples at −3 agree with the same oscillator. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Meter.Thirteen
open Link (near nearRun)
open Two (Data)
set_option Elab.async false

variable {x : Row} {p : Data} {a : Mode} {n : Nat}

theorem Ordered.arrive (h : Ordered x p) (e : sends p a=true) (n : Nat) :
    Cycle.Miss (remote x a n) (arrival n p a+8) := by
  obtain ⟨l,d⟩ := h.delivery e n
  have m := limits p a
  let j := arrival n p a/13-1
  have z : Cycle.date j+5=arrival n p a := by
    unfold Cycle.date j arrival links
    omega
  have u : Fire (remote x a n (Cycle.date j+5)) := by rw [z];exact ⟨l.1,l.now.2⟩
  have lower : ∀i<Cycle.date j+5,remote x a n i (-3)=Meter.Thirteen.beat 3 i :=
    fun i r => h.rhythm n a (fun k v => d k (by omega : k<arrival n p a)) 3
  have f (i : Nat) :
      remote x a n (Cycle.date j+5+i)=run (remote x a n (Cycle.date j+5)) i := by
    have k : tick a≤Cycle.date j+5 := by rw [z];unfold tick arrival;omega
    obtain ⟨b,c⟩ := Nat.exists_eq_add_of_le k
    rw [c,Nat.add_assoc,resumed,resumed,run_add,nearRun]
  rw [show arrival n p a+8=Cycle.date j+13 by omega]
  exact (Cycle.fromZero lower u f).2.2.2

theorem Ordered.dark (h : Ordered x p) (e : sends p a=false) (n t : Nat) :
    remote x a n t (-3)=Meter.Thirteen.beat 3 t ∧ ¬Cycle.alarm (remote x a n) t :=
  ⟨h.rhythm n a (fun i _ => h.noReturn e n i) 3,
   Cycle.dormant (fun _ _ => h.rhythm n a (fun i _ => h.noReturn e n i) 3)⟩

def Answers (y : Nat → Row) (on : Bool) (t : Nat) :=
  ((∃i,Cycle.alarm y i) ↔ on=true) ∧
  (on=true → Pulse (y t) 0 ∧ FirstAt (fun i => hit (y i) 0) t ∧ Cycle.Miss y (t+8)) ∧
  (on=false → ∀i,y i (-3)=Meter.Thirteen.beat 3 i ∧ ¬hit (y i) 0 ∧ ¬Cycle.alarm y i)

theorem Ordered.answers (h : Ordered x p) (a : Mode) (n : Nat) :
    Answers (remote x a n) (sends p a) (arrival n p a) := by
  cases e : sends p a
  · exact ⟨iff_of_false (fun ⟨i,g⟩ => (h.dark e n i).2 g) Bool.false_ne_true,
      fun g => False.elim (Bool.false_ne_true g),
      fun _ i => ⟨(h.dark e n i).1,h.noReturn e n i,(h.dark e n i).2⟩⟩
  have u := h.arrive e n
  obtain ⟨l,d⟩ := h.delivery e n
  exact ⟨iff_of_true ⟨_,u.2.2.2.1⟩ rfl,fun _ => ⟨l,⟨l.now,d⟩,u⟩,
    fun g => False.elim (Bool.false_ne_true g.symm)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
