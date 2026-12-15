import Rule30.WatchHeadCanalLatchResult

/-! A single theorem for the sixteen whole histories, including
every tick before, between and after the two optional changes.
Without interventions this is the ordinary Rule 30 evolution. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Flare
open Column.Heartbeat (pulse)
set_option maxRecDepth 4500

variable (n : Nat) (a b e f : Bool)

def history (t : Nat) :=
  if t<epoch n then run (start n a b) t
  else if t<epoch n+4 then
    run (edit (run (start n a b) (epoch n)) (post n) e) (t-epoch n)
  else run (stage n a b e f) (t-(epoch n+4))

theorem original (t : Nat) :
    history n a b false false t=run (start n a b) t := by
  rw [history]
  split
  · rfl
  split
  · rw [edit,if_neg Bool.false_ne_true,←run_add,Nat.add_sub_of_le (by omega)]
  rw [stage,middle,edit,if_neg Bool.false_ne_true,edit,if_neg Bool.false_ne_true,
    ←run_add,←run_add,show epoch n+(4+(t-(epoch n+4)))=t by omega]

theorem prefixAt (t : Nat) (l : t<epoch n+4) (i : Int) (u : i≤2) :
    history n a b e f t i=run (start n a b) t i := by
  rw [history]
  split
  · rfl
  have p : 6<post n := by unfold post point;rw [Oscillator.coordinate];omega
  have q := (Sluice.ordinary _ (post n) 4).west (x:=run (start n a b) (epoch n))
    (west _ _ e) (t-epoch n) (by omega) i (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega : epoch n≤t)] at q

theorem afterAt (t : Nat) (l : epoch n+4≤t) :
    history n a b e f t=run (stage n a b e f) (t-(epoch n+4)) := by
  rw [history,if_neg (by omega),if_neg (by omega)]

theorem toGate (t : Nat) (l : t<epoch n+4) :
    history n a b e f t 2=pulse t ∧ ¬Prefix.alarm.fires (history n a b e f t) := by
  have r : t<deadline n := by unfold deadline Oscillator.delay T;omega
  constructor
  · rw [prefixAt _ _ _ _ _ _ l _ (by omega)]
    exact (calibrated n a b).unchanged _ r
  intro s
  apply quietUntil n a b t (fun _ => Nat.le_of_lt r)
  intro j
  have h : Prefix.alarm.start+↑j.val≤2 := by
    have p : j.val<4 := j.isLt
    change -2+↑j.val≤(2:Int);omega
  rw [←prefixAt n a b e f t l _ h]
  exact s j

theorem negative (p : answer a b e f=false) (t : Nat) :
    history n a b e f t 2=pulse t ∧ ¬Prefix.alarm.fires (history n a b e f t) := by
  by_cases l : t<epoch n+4
  · exact toGate _ _ _ _ _ _ l
  have q := leg n a b e f
  rw [p] at q
  have r := q.silent (t:=epoch n+4) (by unfold T;omega)
  rw [afterAt _ _ _ _ _ _ (by omega)]
  refine ⟨?_,fun z => r.1 ⟨_,z⟩⟩
  rw [r.2.2,Nat.add_sub_of_le (by omega : epoch n+4≤t)]

theorem active (p : answer a b e f=true) :
    Flare.first (stage n a b e f) (deadline n-(epoch n+4)+1) := by
  have h := leg n a b e f
  rw [p] at h
  have z := h.ready (t:=epoch n+4) (by unfold T;omega)
  have g : Key.begins (stage n a b e f) := by
    refine ⟨47+(2-Flare.site (8*(epoch n+4)%11)),?_⟩
    intro i hi
    rw [z.1 i (by unfold Flare.site;omega)]
    exact Flare.same (by omega)
  rw [show deadline n-(epoch n+4)+1=8+3+26*(Oscillator.count (T n)+2) by
    unfold deadline Oscillator.delay Oscillator.count T;omega]
  exact Key.sent g h.1 h.2

theorem broken (p : answer a b e f=true) :
    (∀t<deadline n,history n a b e f t 2=pulse t) ∧
    pulse (deadline n)=true ∧ history n a b e f (deadline n) 2=false ∧
    Prefix.alarm.fires (history n a b e f (deadline n+1)) ∧
    ∀t≤deadline n,¬Prefix.alarm.fires (history n a b e f t) := by
  have k : epoch n+4≤deadline n := by unfold deadline Oscillator.delay T;omega
  have q := active n a b e f p
  have g := (leg n a b e f).ready (t:=epoch n+4) (by unfold T;omega)
  obtain ⟨_,r,_,h⟩ := Column.Heartbeat.clock g q
  refine ⟨?_,(positive n a).2.1,?_,?_,?_⟩
  · intro t l
    by_cases u : t<epoch n+4
    · exact (toGate n a b e f t u).1
    rw [afterAt _ _ _ _ _ _ (by omega),r _ (by omega),Column.Heartbeat.pattern,pulse,pulse,
      show (t-(epoch n+4)+7*(8*(epoch n+4)%11))%11=t%11 by omega]
  · rw [afterAt _ _ _ _ _ _ k,h]
  · rw [afterAt _ _ _ _ _ _ (by omega),Prefix.fires,
      show deadline n+1-(epoch n+4)=deadline n-(epoch n+4)+1 by omega]
    exact q.1
  intro t l
  by_cases u : t<epoch n+4
  · exact (toGate n a b e f t u).2
  rw [afterAt _ _ _ _ _ _ (by omega),Prefix.fires]
  exact q.2 _ (by omega)

end Rule30.Cable.Latch
