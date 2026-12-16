import Rule30.WatchHeadCanalTwinNor

/-! The detector is the same four consecutive observations of site
−3 at every tick, from the start of the program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Meter.Thirteen
open Rule30.CyclicScan.Twin (Bits)
open TwinGate.Line (Answers)
set_option Elab.async false

def tick (t n : Nat) := 130*t+1755+1677*n

def Finished (y : Nat → Row) (t n : Nat) (z : Bits) :=
  (∀i<t,Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0) ∧
  Ready (y t) (source t n) z ∧ (∀i,y (t+i)=run (y t) i)

variable {y : Nat → Row} {x : Row} {z : Bits} {t i n : Nat}

theorem natural (h : Ready (run x t) (source t n) z) :
    Finished (run x) t n z :=
  ⟨fun _ l => priorSafe h.1 (Nat.le_of_lt l),h,run_add x t⟩

theorem Finished.arrival (h : Finished y t n z) (a : accepts z=true) :
    Pulse (y (tick t n)) 0 ∧ FirstAt (fun i => hit (y i) 0) (tick t n) := by
  obtain ⟨p,q⟩ := h.2.1.on a
  have r := deliver p q (links t n)
  rw [show source t n-41*↑(links t n)=0 by unfold source;omega] at r
  rw [show tick t n=t+(78+129*links t n) by unfold tick links;omega,h.2.2]
  refine ⟨r.2,?_,?_⟩
  · change hit (y (t+(78+129*links t n))) 0
    rw [h.2.2];exact r.1.1
  intro j l
  by_cases e : j<t
  · exact (h.1 j e).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  change ¬hit (y (t+k)) 0
  rw [h.2.2]
  exact r.1.2 k (by omega)

theorem Finished.silent (h : Finished y t n z) (a : accepts z=false) (i : Nat) :
    ¬hit (y i) 0 := by
  by_cases l : i<t
  · exact (h.1 _ l).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [h.2.2]
  have q := h.2.1.off a (links t n) k
  rwa [show source t n-41*↑(links t n)=0 by unfold source;omega] at q

theorem Finished.rhythm (h : Finished y t n z) (e : ∀k<i,¬hit (y k) 0) :
    Lower (y i) 0 (11+i) := by
  by_cases l : i<t
  · exact (h.1 _ l).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  clear l
  induction j with
  | zero =>
    have r := TwinGate.Line.reach h.2.1.1 (links t n)
    rw [show source t n-41*↑(links t n)=0 by unfold source;omega] at r
    exact r.phase (by unfold links;omega)
  | succ j ih =>
    have u := (ih (fun i g => e i (by omega))).next (e (t+j) (by omega))
    rw [h.2.2] at u
    rw [h.2.2,←Nat.add_assoc t j 1]
    exact u

theorem Finished.answers (h : Finished y t n z) :
    Answers y (accepts z) (tick t n) := by
  cases a : accepts z
  · have r (i : Nat) : y i (-3)=Meter.Thirteen.beat 3 i :=
      h.rhythm (fun j _ => h.silent a j) 3
    exact ⟨iff_of_false (fun ⟨_,l⟩ => Cycle.dormant (fun j _ => r j) l) Bool.false_ne_true,
      fun l => False.elim (Bool.false_ne_true l),
      fun _ i => ⟨r i,h.silent a i,Cycle.dormant (fun j _ => r j)⟩⟩
  obtain ⟨q,v⟩ := h.arrival a
  let j := 10*t+134+129*n
  have u : Cycle.date j+5=tick t n := by unfold Cycle.date j tick;omega
  have f : Fire (y (Cycle.date j+5)) := by rw [u];exact ⟨q.1,q.now.2⟩
  have b : ∀i<Cycle.date j+5,y i (-3)=Meter.Thirteen.beat 3 i :=
    fun _ _ => h.rhythm (fun k _ => v.2 k (by omega)) 3
  have e (i : Nat) : y (Cycle.date j+5+i)=run (y (Cycle.date j+5)) i := by
    obtain ⟨m,r⟩ := Nat.exists_eq_add_of_le (by unfold tick at u;omega : t≤Cycle.date j+5)
    rw [r,Nat.add_assoc,h.2.2,h.2.2,run_add]
  have c := (Cycle.fromZero b f e).2.2.2
  rw [show Cycle.date j+13=tick t n+8 by omega] at c
  exact ⟨iff_of_true ⟨_,c.2.2.2.1⟩ rfl,fun _ => ⟨q,v,c⟩,fun l => by contradiction⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
