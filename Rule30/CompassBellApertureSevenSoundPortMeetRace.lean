import Rule30.CompassBellApertureSevenSoundPortMeetRun

/-! A simulation of two concurrent cyclic tag runs. The race
halts if the east tape becomes empty while the west tape is
still live. The earlier west exhaustion is absorbing for this
decision, irrespective of the east tape thereafter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Spool (program)

abbrev PairState := CTS.Config program × CTS.Config program
def start (m n : Nat) : PairState := (source m 0,source n 0)
def stepPair (c : PairState) := (CTS.next c.1,CTS.next c.2)
def win (c : PairState) := CTS.halted c.2 ∧ ¬CTS.halted c.1

variable {m n i k t : Nat} {c : PairState} {x : Row}

theorem emptyAt (l : i≤4*k) : CTS.halted (source k i) ↔ i=4*k := by
  obtain ⟨j,q,⟨u,_,d⟩,rfl⟩ := indexed l l
  rw [sourceAt u (d.imp_right And.left),CTS.halted]
  by_cases h : j=k
  · have e : q=.a := d.resolve_right (by omega)
    subst q;subst j
    rw [Nat.sub_self];exact iff_of_true rfl rfl
  have a : delay q≤3 := (limits q).1
  have b : 4*j+delay q≠4*k := by omega
  rw [show k-j=k-j-1+1 by omega]
  cases q <;> simp only [Spool.state,Spool.tape,Spool.stack,not_false_eq_true,
    List.cons_ne_nil,b]

theorem clockBound (h : i≤4*m) (l : i≤4*n) : scan (row m n) i≤date n := by
  obtain ⟨j,q,v,rfl⟩ := indexed h l
  rw [seen v,atTime]
  have a : delay q≤3 := (limits q).1
  rcases v with ⟨_,g,rfl|⟨_,r⟩⟩
  · simp only [delay,date];omega
  unfold date;omega

theorem calm (m n : Nat) (l : t≤date n) : ¬Sound.alarmBit.fires (run (row m n) t) := by
  by_cases g : m≤n
  · exact (unbroken g t).silent
  exact ((broken (Nat.lt_of_not_ge g)).earlier t (by unfold date at l;unfold contact;omega)).silent

theorem delayPos (h : i<4*m) (l : i<4*n) :
    0<wait (run (row m n) (scan (row m n) i)) := by
  have e (z : Bool) : vacant (run (row m n) (scan (row m n) i)) z=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have u : i<4*rank z m n := by cases z <;> simp [rank,h,l]
    exact Nat.ne_of_lt u ((emptyAt (Nat.le_of_lt u)).mp
      ((full (Nat.le_of_lt h) (Nat.le_of_lt l) z).empty.mp a))
  rw [wait,done,e,e]
  simp only [Bool.false_or, Bool.false_eq_true,if_false]
  split <;> decide

theorem single (k i : Nat) : source k (i+1)=CTS.next (source k i) := by
  rw [source,Spool.sourceAdd];rfl

def Active (c : PairState) (x : Row) :=
  ∃m n i,i≤4*m ∧ i≤4*n ∧ c=(source m i,source n i) ∧
    x=run (row m n) (scan (row m n) i)

def Rel (c : PairState) (x : Row) :=
  Active c x ∨ (CTS.halted c.1 ∧ ¬Sound.alarmBit.eventually x)

theorem finish (h : Rel c x) (g : win c) : Sound.alarmBit.eventually x := by
  rcases h with ⟨m,n,i,a,b,rfl,rfl⟩|⟨e,_⟩
  · have f := (emptyAt b).mp g.1
    have e : i≠4*m := fun l=>g.2 ((emptyAt a).mpr l)
    have p : n<m := by omega
    subst i
    rw [stamp (by omega) (by omega)]
    refine ⟨66,?_⟩
    rw [←run_add,show date n+66=contact n+1 by unfold date contact;omega]
    exact (broken p).hit
  exact False.elim (g.2 e)

theorem sink (g : CTS.halted c.1) (s : ¬Sound.alarmBit.eventually x) :
    Rel (stepPair c) (run x 1) ∧ ∀u<1,¬Sound.alarmBit.fires (run x u) := by
  refine ⟨.inr ⟨?_,?_⟩,fun u _ a=>s ⟨u,a⟩⟩
  · change CTS.halted (CTS.next c.1)
    rw [CTS.halted] at g
    rw [CTS.next,g]
    exact g
  rintro ⟨t,v⟩
  exact s ⟨1+t,by rw [run_add];exact v⟩

theorem advance (h : Rel c x) (g : ¬win c) :
    ∃k : Nat,0<k ∧ Rel (stepPair c) (run x k) ∧ ∀u<k,¬Sound.alarmBit.fires (run x u) := by
  rcases h with ⟨m,n,i,a,b,rfl,rfl⟩|⟨e,r⟩
  · by_cases v : i=4*m
    · refine ⟨1,by decide,sink ((emptyAt a).mpr v) ?_⟩
      rintro ⟨t,q⟩
      rw [←run_add] at q
      exact (unbroken (m:=m) (n:=n) (by omega) _).silent q
    have e : i≠4*n := fun f=>g ⟨(emptyAt b).mpr f,mt (emptyAt a).mp v⟩
    have r : i+1≤4*m := by omega
    have w : i+1≤4*n := by omega
    refine ⟨_,delayPos r w,.inl ⟨m,n,i+1,r,w,?_,?_⟩,?_⟩
    · rw [stepPair,single,single]
    · rw [←run_add,scan]
    intro u l
    rw [←run_add]
    apply calm
    have f := clockBound r w
    rw [scan] at f
    omega
  exact ⟨1,by decide,sink e r⟩

def simulation : Simulation stepPair win Sound.alarmBit where
  Rel := Rel
  finish := finish
  advance := advance

theorem race (m n : Nat) :
    Halts stepPair win (start m n) ↔ Sound.alarmBit.eventually (row m n) := by
  have h : Rel (start m n) (run (row m n) 193) :=
    .inl ⟨m,n,0,by omega,by omega,rfl,rfl⟩
  rw [simulation.correct h]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨193+u,by rw [run_add];exact e⟩
  intro e
  have q := broken ((exact m n).mp e)
  refine ⟨contact n+1-193,?_⟩
  rw [←run_add,show 193+(contact n+1-193)=contact n+1 by unfold contact;omega]
  exact q.hit

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
