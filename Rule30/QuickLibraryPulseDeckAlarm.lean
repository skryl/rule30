import Rule30.QuickLibraryPulseDeckRun

/-!
A fixed pattern marks a probe on a high control. The proof checks
every intermediate time against the present or following issue.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck
open Packet
set_option maxRecDepth 4096

def head (c : Card) (b : Bool) := c.input (tag b)
def mark := head .probe true

def alarm : Detector where
  start := -104
  pattern := List.ofFn (fun i : Fin 117 => mark.testBit i.val)
  nonempty := by simp

variable {x : Row} {b : Bool} {c : Card} {p : Watched.Control.Rail} {w k a d : Nat}

theorem alarm_iff : alarm.fires x ↔ Has x (-104) 117 mark := by
  constructor
  · intro h i hi
    have a := h ⟨i,by simpa only [alarm,List.length_ofFn] using hi⟩
    simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a.symm
  intro h i
  have a := h i.val (by simpa only [alarm,List.length_ofFn] using i.isLt)
  simpa only [alarm,List.get_eq_getElem,List.getElem_ofFn] using a.symm

theorem Ready.header (h : Ready x c p b w) : Has x (-104) 117 (head c b) := by
  intro i hi
  have e := c.low w 13
  rw [show w%2^13=tag b from h.register] at e
  rw [head,←e,show x (-104+↑i)=(c.input w).testBit i from h.armed i,
    Nat.testBit_mod_two_pow,decide_eq_true (by omega
      : i<104+13),Bool.true_and]

def overlap (k a d : Nat) :=
  evolve a k % 2^(117-2*k) == (d >>> k) % 2^(117-2*k)

theorem compared (u : Has x (-104) 117 a)
    (v : Has (run x k) (-104) 117 d) (le : k≤52) :
    overlap k a d=true := by
  rw [overlap,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases lt : i<117-2*k
  · rw [u.after k (m:=117-2*k) (by omega) i lt,v _ (by omega),
      show (-104:Int)+↑(k+i:Nat)= -104+↑k+↑i by omega]
  simp [lt]

set_option maxHeartbeats 4000000 in
private theorem collision (c : Card) (b : Bool) :
    (overlap 0 (head c b) mark=true ↔ c=.probe ∧ b=true) ∧
    (∀ r : Fin 52, overlap (r.val+1) (head c b) mark=false) ∧
    (∀ r : Fin 51, overlap (r.val+1) mark (head c b)=false) := by
  cases c with
  | probe => cases b <;> decide +kernel
  | slot l r => cases l <;> cases r <;> cases b <;> decide +kernel

theorem Ready.report (h : Ready x c p b w) :
    alarm.fires x ↔ c=.probe ∧ b=true := by
  rw [alarm_iff]
  constructor
  · intro hit
    exact (collision c b).1.mp (compared (k:=0) h.header hit (by decide))
  rintro ⟨rfl,rfl⟩
  exact h.header

theorem Ready.between {u : Nat} (h : Ready x c p b w) (after : Has (run x 104) (-104) 117 u)
    (safe : ∀ r : Fin 51, overlap (r.val+1) mark u=false)
    (positive : 0<k) (early : k<104) : ¬alarm.fires (run x k) := by
  intro fired
  have hit := alarm_iff.mp fired
  by_cases le : k≤52
  · have e := (collision c b).2.1 ⟨k-1,by omega⟩
    change overlap (k-1+1) _ _=false at e
    rw [show k-1+1=k by omega,compared h.header hit le] at e
    contradiction
  have e := safe ⟨103-k,by omega⟩
  rw [show 104=k+(103-k+1) by omega,run_add] at after
  change overlap (103-k+1) _ _=false at e
  rw [compared hit after (by omega)] at e
  contradiction

theorem Ready.quiet {z : Bool} {r : Watched.Control.Rail} {v : Nat} {g : Card}
    (h : Ready x c p b w) (next : Ready (run x 104) g r z v)
    (positive : 0<k) (early : k<104) : ¬alarm.fires (run x k) :=
  h.between next.header (collision g z).2.2 positive early

theorem exact_time (s : Script) (h : Reg b w) (t : Nat) :
    alarm.fires (run (start s w) t) ↔
      t%104=0 ∧ s (t/104)=.probe ∧ control s w (t/104)=true := by
  have a := running s h (t/104)
  by_cases e : t%104=0
  · have r := a.report
    rw [show 104*(t/104)=t by omega] at r
    exact r.trans (and_iff_right e).symm
  have v := running s h (t/104+1)
  rw [Nat.mul_succ,run_add] at v
  have q := a.quiet v (show 0<t%104 by omega) (by omega)
  rw [←run_add,show 104*(t/104)+t%104=t by omega] at q
  simp [q,e]

abbrev State := Nat × Nat
def advance (s : Script) (a : State) : State := (a.1+1,(s a.1).next a.2)
def done (s : Script) (a : State) := s a.1=.probe ∧ a.2.testBit 2=true

def simulation (s : Script) : Simulation (advance s) (done s) alarm where
  Rel a x := Reg (a.2.testBit 2) a.2 ∧ x=seed (tape s a.1) a.2
  finish := by
    rintro ⟨n,w⟩ _ ⟨h,rfl⟩ hit
    exact ⟨0,(staged s n h).report.mpr hit⟩
  advance := by
    rintro ⟨n,w⟩ _ ⟨h,rfl⟩ live
    have a := staged s n h
    have b := h.next (s n)
    have r : Reg (((s n).next w).testBit 2) ((s n).next w) := by rw [b.bit];exact b
    have v := staged s (n+1) r
    rw [←a.execute] at v
    refine ⟨104,by decide,⟨r,a.execute⟩,?_⟩
    intro i hi
    cases i with
    | zero => exact fun hit => live (a.report.mp hit)
    | succ i => exact a.quiet v (by omega) hi

theorem correct (s : Script) (h : Reg b w) :
    Halts (advance s) (done s) (0,w) ↔ alarm.eventually (start s w) :=
  (simulation s).correct ⟨h.bit.symm ▸ h,rfl⟩

end Rule30.Quick.Seven.Library.Pulse.Deck
