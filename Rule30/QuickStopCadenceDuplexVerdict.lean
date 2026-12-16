import Rule30.QuickStopCadenceDuplexSwitch
import Rule30.QuickStopTandemAlarm

/-! A high generated bit keeps the clock quiet. A low generated bit selects the physical alarm. These are separate one-cell comparison runs. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

def mask (b : Bool) := 2^(52+tick b)
def changedSeed (b : Bool) := Chime.after (bits (!b) b) (tick b) (mask b) (tick b)
def history (b : Bool) (t : Nat) :=
  if t<tick b then run (board (!b) b) t else run (edited b) (t-tick b)

theorem entry (b : Bool) :
    Primed (edited b) ∧ ∀ n,Upper (edited b) n (changedSeed b) := by
  let k := if b then 4 else 2
  have q : 11*k=tick b := by cases b <;> rfl
  have p := ((init (!b) b).path (w:=27) (k:=k) (east _ _)
    (by decide) (by unfold k;cases b <;> decide +kernel)).2.2
  have m (n : Nat) := Chime.transfer (init (!b) b) (n:=n) (east _ _) p (d:=tick b)
    (mask:=mask b) (by omega) (by unfold mask k;cases b <;> decide)
  have v : Chime.restart (board (!b) b) (tick b) (mask b) (11*k)=edited b := by
    rw [q,Chime.offset _ (Nat.le_refl _),Nat.sub_self,run,mask,Chime.change]
    unfold edited sampleAt rail
    cases b <;> rfl
  refine ⟨v ▸ (m 0).1,fun n => ?_⟩
  have r := (m n).2.1
  rw [v,q] at r
  exact r

set_option maxRecDepth 7000
set_option maxHeartbeats 15000000

theorem survives : Port.Queue.Stable (edited false) :=
  Port.Queue.quiet (entry false).1 ((entry false).2 _) (n:=22) (i:=15) (by decide +kernel)

theorem releases : Map.Loss (edited true) 439 :=
  alarm_of (n:=37) (entry true).1 ((entry true).2 _) (by decide +kernel)

theorem stays (t : Nat) : history false t 3=idle t := by
  rw [history,show tick false=22 by decide]
  split
  · exact (finish (a:=true) (b:=false) (Or.inl rfl)).1 t (by change t<340;omega)
  rw [survives,idle,idle,show (t-22)%11=t%11 by omega]

theorem omitted (t : Nat) : ¬Tandem.alarm (history false) t :=
  Tandem.quiet (fun i _ => stays i)

theorem prior {t : Nat} (h : t<483) : history true t 3=idle t := by
  rw [history,show tick true=44 by decide]
  split
  · exact silent t
  rw [releases.1 _ (by omega),idle,idle,show (t-44)%11=t%11 by omega]

theorem emitted (t : Nat) : Tandem.alarm (history true) t ↔ t=483 := by
  by_cases l : t<483
  · exact iff_of_false (Tandem.quiet (fun _ e => prior (by omega))) (by omega)
  have m (u : Nat) (a : 44≤u) : history true u=run (edited true) (u-44) :=
    if_neg (by change ¬u<44;omega)
  rw [Tandem.alarm,m _ (by omega),m _ (by omega),m _ (by omega),m _ (by omega),m _ (by omega),
    show t-4-44=t-44-4 by omega,show t-3-44=t-44-3 by omega,
    show t-2-44=t-44-2 by omega,show t-1-44=t-44-1 by omega,
    show (4≤t)=(4≤t-44) by apply propext;omega]
  exact (releases.2.1 _).trans (by omega)

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
