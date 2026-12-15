import Rule30.WatchHeadCanalOscillator

/-! The receiver is an actual period-eleven column. There is no
external sample schedule. A missing high at site 2 is followed one
ordinary tick later by the first stationary 0011 at sites −2..1. -/
namespace Rule30.Cable.Oscillator
open Rotor.Front.Pair.Compass.Queue
open Flare
open Column.Heartbeat (pulse lost breaks)
open Center (word_bit)
open Center.Reverse (word short)

def delay (T : Nat) := 209*T+314
def calibrated (x : Row) (T : Nat) := Key.Open (run x T) (count T) true

variable {T : Nat} {x : Row} (h : calibrated x T)

theorem primed {m : Nat} (u : ∀i<Flare.site m+4,x i=bit (47+(i-Flare.site m))) : Armed x (Flare.site m) := by
  constructor
  · exact fun i hi => u i (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases g : j<4
  · have l : ∀ i : Fin 4,bit (47+↑i.val)=(8:Nat).testBit i.val := by decide +kernel
    rw [word_bit _ _ g,u _ (by unfold Flare.site;omega),
      show Flare.site m+↑j-Flare.site m=↑j by omega]
    exact l ⟨j,g⟩
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 8<2^4) l)]

namespace calibrated
include h

theorem frozen : Base x (142+72*↑T) (37-71*↑T) := by
  have q := Back.past (Key.base (show Key.Open (run x T) (count T) true from h))
  rw [show Key.address (count T)-32*↑T=142+72*↑T by unfold Key.address count gate;omega] at q
  exact q

theorem west (i : Int) (e : i<142+72*↑T) : x i=bit (47+(i-Flare.site 0)) := by
  rw [h.frozen _ e]
  exact same (by unfold Flare.site;omega)

theorem armed : Armed x (Flare.site 0) :=
  primed (fun i hi => h.west i (by unfold Flare.site at hi;omega))

theorem alarm : rings x ↔ run x T (pin T)=true :=
  Key.exact (Key.starting h.armed.1) h

theorem event : (∃t,lost x t) ↔ run x T (pin T)=true :=
  (Column.Heartbeat.event h.armed).trans h.alarm

theorem firstAlarm (v : run x T (pin T)=true) : first x (delay T+1) := by
  rw [show delay T+1=T+3+26*(count T+2) by unfold delay count;omega]
  exact Key.sent (Key.starting h.armed.1) h v

theorem whenLost (t : Nat) : breaks x t ↔ t=delay T ∧ run x T (pin T)=true := by
  rw [Column.Heartbeat.first_miss h.armed]
  constructor
  · intro q
    have v := h.alarm.mp q.rings
    exact ⟨Nat.succ.inj (q.unique (h.firstAlarm v)),v⟩
  rintro ⟨rfl,v⟩
  exact h.firstAlarm v

theorem stable (v : run x T (pin T)=false) :
    Column.Heartbeat.intact x ∧ (∀ t,run x t 2=pulse t) ∧
      ∀ p,0<p → (∀ t,run x (t+p) 2=run x t 2) → 11≤p := by
  have b := Column.Heartbeat.rhythm h.armed (by rw [h.alarm,v];decide)
  simpa only [Nat.mul_zero,Nat.add_zero] using b

theorem missing (v : run x T (pin T)=true) :
    (∀t<delay T,run x t 2=pulse t) ∧ pulse (delay T)=true ∧
    run x (delay T) 2=false ∧ breaks x (delay T) ∧ first x (delay T+1) := by
  have a := h.firstAlarm v
  obtain ⟨_,b,c,d⟩ := Column.Heartbeat.clock h.armed a
  simp only [Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero] at b c
  exact ⟨b,c,d,Column.Heartbeat.missing h.armed a,a⟩

theorem unchanged (t : Nat) (a : t<delay T) : run x t 2=pulse t := by
  cases v : run x T (pin T)
  · exact (h.stable v).2.1 t
  exact (h.missing v).1 t a

end calibrated

theorem empty (T : Nat) (e : 4∣T) :
    ∀t,run (idle T) t 2=pulse t := by
  have a : calibrated (idle T) T := Key.opens ..
  have f : run (idle T) T (pin T)=false := by
    rw [lineAfter T T _ (by unfold seam;omega),
      show pin T-home T=1-↑T by unfold home;omega]
    exact congrFun (normal e) 1 |>.trans quiet
  exact (a.stable f).2.1

end Rule30.Cable.Oscillator
