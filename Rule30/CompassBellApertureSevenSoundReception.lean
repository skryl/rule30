import Rule30.CompassBellApertureSevenSoundMode
import Rule30.CompassBellApertureSevenSoundCopies

/-! Every fixed station uses the same phase. The preparation can
also be tested with the full eastern half-line replaced at contact. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def distance (t m : Nat) := t+7+13*m
def base (t m : Nat) := Canal.site (distance t m)
def At (x : Row) (t m : Nat) (a : Bool) := Input (run x t) (base t m) a
def date (t m : Nat) := 130*t+961+1677*m

variable {x : Row} {t m : Nat} {a : Bool}

theorem shield (h : Lower x (base t m) 6) : Lower x (Landing.base t m) 8 := by
  have g := farther h 2
  rw [show base t m-41*↑(2:Nat)=Landing.base t m by
    unfold base distance Landing.base Canal.Latch.origin Canal.Latch.distance Canal.site;omega] at g
  exact g

theorem start (h : At x t m a) : Lower x 0 0 := by
  have g := farther (Canal.Latch.initial (shield h.1.1)) (13*m)
  rw [show Canal.site (13*m)-41*↑(13*m:Nat)=0 by unfold Canal.site;omega] at g
  exact g.phase (by omega)

theorem untouched (h : At x t m a) : Quiet x (t+1) :=
  fun _ e => Canal.Latch.before (shield h.1.1) _ (by omega)

theorem first (h : At x t m true) : First x (date t m-1) := by
  have q := Canal.fires (reaches h (distance t m)).1
  rw [show date t m-1=t+(57+129*distance t m) by unfold date distance;omega]
  refine ⟨by rw [run_add];exact q.1,?_⟩
  intro i e
  by_cases l : i≤t
  · exact untouched h i (by omega)
  rw [show i=t+(i-t) by omega,run_add]
  exact q.2 _ (by omega)

theorem broken (h : At x t m true) : Break x (date t m) := by
  have q := failure (start h) (first h) (by unfold date;omega) (by unfold date;omega)
  rwa [Nat.sub_add_cancel (by unfold date;omega : 1≤date t m)] at q

theorem silent (h : At x t m false) : Rings x := by
  apply quiet (start h)
  rintro ⟨i,f⟩
  by_cases u : i≤t
  · exact untouched h _ (by omega) f
  rw [show i=t+(i-t) by omega,run_add] at f
  exact Canal.absent (off h) ⟨_,f⟩

theorem verdict (h : At x t m a) :
    (alarmBit.eventually x ↔ a=true) ∧ (Failed x ↔ a=true) := by
  cases a
  · have q := (silent h).safe
    exact ⟨iff_of_false q.1 (by decide),iff_of_false q.2 (by decide)⟩
  have q := broken h
  exact ⟨iff_of_true ⟨_,q.first.1⟩ rfl,iff_of_true q.failed rfl⟩

theorem across (h : At x t m a) (j : Nat) : At (view x j) t (m+j) a := by
  rw [At,live]
  have e : base t (m+j)-533*↑j=base t m := by unfold base distance Canal.site;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [view,show base t (m+j)-↑i-533*↑j=base t m-↑i by omega]
    exact h.1.1 _
  · intro i u
    rw [view,show base t (m+j)+1+↑i-533*↑j=base t m+1+↑i by omega]
    exact h.1.2 i u
  rw [view,show base t (m+j)+33-533*↑j=base t m+33 by omega,h.2]

theorem phased (h : Prepared x (base t m)) {i : Nat} (q : Quiet x i) :
    Lower (run x i) 0 (t+i) := by
  induction i with
  | zero =>
    have z := farther h.1 (distance t m)
    rw [show base t m-41*↑(distance t m)=0 by unfold base Canal.site;omega] at z
    exact z.phase (by unfold distance;omega)
  | succ i ih =>
    exact (ih (fun j u => q j (by omega))).next
      (fun g => q i (by omega) ((Canal.atZero _).mpr g))

theorem kept (h : Input x (base t m) false) : Landing.InPhase x t :=
  fun _ => normal (phased h.1 (fun j _ f => Canal.absent (off h) ⟨j,f⟩))

theorem changed (h : Input x (base t m) true) :
    alarmBit.fires (run x (date t m-t)) ∧
    ∀i<date t m-t,face (run x i)=beat (t+i) := by
  have g := Canal.fires (reaches h (distance t m)).1
  rw [show date t m-t=57+129*distance t m+1 by unfold date distance;omega]
  refine ⟨(alarmBit_iff _).mpr ?_,?_⟩
  · exact disturbed (phased h.1 g.2) g.1 (by unfold distance;omega)
  exact fun i l => normal (phased h.1 (fun j u => g.2 j (by omega)))

theorem control (h : Input x (base t m) a) :
    (alarmBit.eventually x ↔ a=true) ∧ (a=false → Landing.InPhase x t) := by
  cases a
  · have q := kept h
    exact ⟨iff_of_false (fun ⟨i,g⟩ => ordinary _ ((q i).symm.trans ((alarmBit_iff _).mp g)))
      (by decide),fun _ => q⟩
  exact ⟨iff_of_true ⟨_,(changed h).1⟩ rfl,by simp⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Shell
