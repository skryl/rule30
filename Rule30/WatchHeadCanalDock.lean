import Rule30.WatchHeadCanalSyncEdit

/-! One fixed fifteen-site detector. Read a temporal register
on each of a sequence of moving rays. The terminal word closes
on the period-thirteen western medium. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
open Fast (Clock Top)
open Ruler (frame)

def detector : Detector :=
  ⟨0,List.ofFn fun i : Fin 15 => (1494:Nat).testBit i.val,by simp⟩
def Seen (x : Row) := ∀ i : Fin 15, x (0+↑i.val)=(1494:Nat).testBit i.val

theorem matchesAt (x : Row) : detector.fires x ↔ Seen x := by
  have e : ∀ i : Fin 15, detector.pattern.get i=(1494:Nat).testBit i.val := by decide +kernel
  exact ⟨fun q i => (q i).trans (e i),fun q i => (q i).trans (e i).symm⟩

theorem necessary {x : Row} (h : detector.fires x) : hit x 0 ∧ x 10=true := by
  have p := (matchesAt x).mp h
  simp only [Seen,Int.zero_add] at p
  have a := p ⟨0,by decide⟩
  have b := p ⟨1,by decide⟩
  have c := p ⟨10,by decide⟩
  exact ⟨⟨a.trans (by decide +kernel),b.trans (by decide +kernel)⟩,c.trans (by decide +kernel)⟩

theorem bits {x : Row} {z : Nat} (p : Top x 0 z) (h : detector.fires x) : z%2^15=1494 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<15
  · rw [decide_eq_true l,Bool.true_and,←p]
    exact (matchesAt x).mp h ⟨i,l⟩
  rw [decide_eq_false l,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : 1494<2^15) (Nat.pow_le_pow_right (by decide) (by omega)))]

def scan : Nat → Nat → Bool
  | 0,_ => true
  | k+1,z => ((z>>>(k+1)) % 2^15 != 1494) && scan k (Ray.hop z)

theorem scanned {k z : Nat} (a : scan k z=true) (i : Nat) (hi : i<k) :
    (Ray.walk z i >>> (k-i)) % 2^15 ≠1494 := by
  induction k generalizing z i with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at a
    cases i with
    | zero =>
      simp only [Ray.walk,Nat.sub_zero]
      exact bne_iff_ne.mp a.1
    | succ i =>
      have e (u n : Nat) : Ray.walk u (n+1)=Ray.walk (Ray.hop u) n := by
        induction n with
        | zero => rfl
        | succ n h => exact congrArg Ray.hop h
      rw [e,Nat.succ_sub_succ]
      exact ih a.2 _ (by omega)

structure Deck where
  gap : Nat
  start : Nat
  stop : Nat
  bound : stop<2^(gap+11)
  walk : Ray.walk start gap=stop
  safe : stop%2^12=1495
  head : start>>>gap=1495
  clear : scan gap start=true

namespace Deck
variable (s : Deck)

def source := lay 0 4 (s.stop>>>1)
def base (u : Nat) := Edge.rewind s.source (↑s.gap+10) (u+s.gap)

theorem top : Top s.source 0 s.stop := by
  intro i
  cases i with
  | zero =>
    have h := congrArg (fun k => Nat.testBit k 0) s.safe
    simp only [Nat.testBit_mod_two_pow] at h
    rw [show s.source (0+↑(0:Nat))=true by rfl]
    exact (show s.stop.testBit 0=true by simpa using h).symm
  | succ i =>
    rw [show (0:Int)+↑(i+1:Nat)=0+1+↑i by omega,source,upper,Nat.testBit_shiftRight,
      Nat.add_comm 1 i]

theorem short : ∀ i>(↑s.gap:Int)+10, s.source i=false := by
  intro i l
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+↑j := ⟨i.toNat,by omega⟩
  rw [s.top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s.bound
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem lock : Locked s.source 0 4 := by
  refine ⟨lower _ _ _,747,by decide,?_⟩
  intro i l
  rw [show (0:Int)+1+↑i=0+↑(1+i:Nat) by omega,s.top]
  have h := congrArg (fun k => Nat.testBit k (1+i)) s.safe
  dsimp only at h
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 1+i<12),Bool.true_and] at h
  rw [h,show 747=1495>>>1 by decide,Nat.testBit_shiftRight]

theorem restored (u : Nat) : run (s.base u) (u+s.gap)=s.source :=
  (Edge.restored s.short _).1

theorem finite (u : Nat) : Edge.Finite (s.base u) :=
  ⟨_,(Edge.restored s.short (u+s.gap)).2 0 (by omega)⟩

theorem opening (u : Nat) : Top (run (s.base u) u) (-↑s.gap) s.start := by
  apply Edge.recoverTop (t:=s.gap) ((s.finite u).run u)
  intro i
  rw [frame,←run_add,s.restored,s.walk,show -↑s.gap+↑i+↑s.gap=(0:Int)+↑i by omega,s.top]

theorem prior (u t : Nat) (l : t<u) : ¬detector.fires (run (s.base u) t) := by
  intro h
  have p := (Edge.restored s.short (u+s.gap)).2 t (by omega) 10 (by omega)
  exact Bool.false_ne_true (p.symm.trans (necessary h).2)

theorem quiet (u t : Nat) : ¬detector.fires (run (s.base u) t) := by
  by_cases h : t<u
  · exact s.prior _ _ h
  by_cases l : t<u+s.gap
  · intro e
    let i := t-u
    have p := ((s.opening u).run i).higher (s.gap-i)
    have g : Top (run (s.base u) t) 0 (Ray.walk s.start i >>> (s.gap-i)) := by
      intro j
      have f := p j
      rw [frame,←run_add,show u+i=t by unfold i;omega,
        show -↑s.gap+↑(s.gap-i:Nat)+↑j+↑i=(0:Int)+↑j by unfold i;omega] at f
      exact f
    exact scanned s.clear i (by unfold i;omega) (bits g e)
  rw [show t=u+s.gap+(t-(u+s.gap)) by omega,run_add,s.restored]
  exact fun e => s.lock.forever 0 _ (necessary e).1

end Deck
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
