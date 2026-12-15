import Rule30.WatchHeadRearmClock

/-!
A single eleven-site detector reads the actual ninth site on tick
sixteen of every active round. A high ninth site in an idle round or
at another phase cannot cause a false alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Packet

def detector : Detector :=
  ⟨0,List.ofFn fun j : Fin 11 => (1876:Nat).testBit j.val,by decide⟩

def sample (x : Row) (j : Nat) : Bool := run x (20*j+16) 9

def First (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀ u<t, ¬detector.fires (run x u)

variable {x : Row} {s : Modes} {t z : Nat}

theorem read (h : Has x 1 13 z) :
    detector.fires x ↔ x 0=false ∧ z%1024=938 := by
  have q : detector.fires x ↔ Has x 0 11 1876 := by
    unfold Detector.fires detector
    simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact ⟨fun h i hi => (h ⟨i,hi⟩).symm,fun h i => (h i i.isLt).symm⟩
  rw [q]
  have e (i : Nat) : (1876:Nat).testBit (i+1)=(938:Nat).testBit i := by
    rw [show i+1=1+i by omega,←Nat.testBit_shiftRight]
    rfl
  constructor
  · intro f
    refine ⟨(f 0 (by decide)).symm,?_⟩
    have m : Watched.Match z 938 10 := by
      intro j hj
      rw [h j (by omega),←e,f _ (by omega)]
      congr 1
      omega
    exact m.clip.trans (by decide)
  rintro ⟨a,b⟩ i hi
  cases i with
  | zero => exact a.symm
  | succ j =>
    change z%2^10=938 at b
    rw [e,←b,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<10),
      Bool.true_and,h j (by omega)]
    congr 1
    omega

theorem Ready.alarm (h : Ready x s t) :
    detector.fires x ↔ s (t/20)=true ∧ t%20=16 ∧ x 9=true := by
  obtain ⟨l,z,hz,u⟩ := h
  have e : z.testBit 8=x 9 := u 8 (by decide)
  rw [read u,l.atZero,←e]
  exact (closed (s (t/20)) ⟨t%20,by omega⟩ z hz).2.1

theorem Armed.alarm (h : Armed x s) (t : Nat) :
    detector.fires (run x t) ↔ s (t/20)=true ∧ t%20=16 ∧ run x t 9=true :=
  (h.all t).alarm

theorem Armed.atSample (h : Armed x s) (j : Nat) :
    detector.fires (run x (20*j+16)) ↔ s j=true ∧ sample x j=true := by
  rw [h.alarm,show (20*j+16)/20=j by omega,show (20*j+16)%20=16 by omega,and_iff_right rfl]
  rfl

theorem Armed.eventual (h : Armed x s) :
    detector.eventually x ↔ ∃ j, s j=true ∧ sample x j=true := by
  constructor
  · rintro ⟨t,f⟩
    have p := (h.alarm t).mp f
    exact ⟨t/20,(h.atSample _).mp (by rwa [show 20*(t/20)+16=t by omega])⟩
  rintro ⟨j,u⟩
  exact ⟨_,(h.atSample j).mpr u⟩

theorem Armed.first (h : Armed x s) (j : Nat) :
    First x (20*j+16) ↔
      s j=true ∧ sample x j=true ∧ ∀ i<j, s i=true → sample x i=false := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,q⟩ := (h.atSample _).mp a
    refine ⟨p,q,?_⟩
    intro i l u
    cases v : sample x i with
    | false => rfl
    | true => exact False.elim (b _ (by omega) ((h.atSample i).mpr ⟨u,v⟩))
  rintro ⟨p,q,r⟩
  refine ⟨(h.atSample _).mpr ⟨p,q⟩,?_⟩
  intro t l f
  obtain ⟨u,v,w⟩ := (h.alarm _).mp f
  have m := r (t/20) (by omega) u
  rw [sample,show 20*(t/20)+16=t by omega,w] at m
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
