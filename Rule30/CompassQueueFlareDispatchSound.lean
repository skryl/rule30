import Rule30.CompassQueueFlareDispatchGate
import Rule30.CompassQueueFlareColumnFocus
import Rule30.CompassQueueFlareHeartbeatPrograms

/-! The prepared packet opens once on either orbit. Its report state
is present exactly on one orbit, where it interrupts the fixed column.
A second copy with the sole reporting digit inverted stays periodic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Fast (Clock)
open Column.Heartbeat (breaks pulse rhythm missing clock)

def send (x : Row) := ∃ n, Key.Open x n true ∧ x (Key.tap n)=true
def delay (t : Nat) := 314+208*t

variable (q : Clock) (k j e s u : Nat)

theorem ready (w : k≤j+1) : Armed (board q k j e s u) (site 0) :=
  Column.prepared (arrival q k j e s u w)

theorem starts (w : k≤j+1) : Key.begins (board q k j e s u) :=
  Key.starting (ready q k j e s u w).1

theorem sent (w : k≤j+1) (t : Nat) :
    send (run (board q k j e s u) t) ↔
      t=contact q s ∧ run (board q k j e s u) (contact q s) (pin q s)=true := by
  constructor
  · rintro ⟨n,b,v⟩
    obtain ⟨rfl,rfl,_⟩ := Key.unique (starts q k j e s u w) b (arrival q k j e s u w)
    exact ⟨rfl,v⟩
  rintro ⟨rfl,v⟩
  exact ⟨_,arrival q k j e s u w,v⟩

theorem once (w : k≤j+1) (t : Nat) :
    send (run (board q k j e s e) t) ↔ t=contact q s := by
  rw [sent q k j e s e w,hot q k j e s w]
  simp

theorem never (w : k≤j+1) (t : Nat) :
    ¬send (run (board q k j e s (e+2^k)) t) := by
  rw [sent q k j e s _ w,cold q k j e s w]
  simp

theorem report (w : k≤j+1) :
    first (board q k j e s e) (contact q s+delay (contact q s)+1) := by
  rw [show contact q s+delay (contact q s)+1=
      contact q s+3+26*(Focus.station (contact q s)+2) by unfold delay Focus.station;omega]
  exact Key.sent (starts q k j e s e w) (arrival q k j e s e w) (hot q k j e s w)

theorem stop (w : k≤j+1) :
    breaks (board q k j e s e) (contact q s+delay (contact q s)) ∧
    ∀ t<contact q s+delay (contact q s), run (board q k j e s e) t 2=pulse t := by
  have h := ready q k j e s e w
  have b := report q k j e s w
  refine ⟨missing h b,fun t l => ?_⟩
  rw [(clock h b).2.1 _ l,Column.Heartbeat.pattern]
  rfl

theorem quiet (w : k≤j+1) : ¬rings (board q k j e s (e+2^k)) := by
  rw [Key.exact (starts q k j e s _ w) (arrival q k j e s _ w)]
  exact Bool.false_ne_true ∘ (cold q k j e s w).symm.trans

theorem perpetual (w : k≤j+1) :
    Column.Heartbeat.intact (board q k j e s (e+2^k)) ∧
    (∀ t, run (board q k j e s (e+2^k)) t 2=pulse t) ∧
    ∀ p,0<p → (∀ t,run (board q k j e s (e+2^k)) (t+p) 2=
      run (board q k j e s (e+2^k)) t 2) → 11≤p :=
  rhythm (ready q k j e s _ w) (quiet q k j e s w)

theorem aligned : 11∣contact q s := by
  rw [contact,←Nat.mul_assoc]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

theorem prepared {x : Row} {t : Nat} (h : Key.Open x (Focus.station t) true) (b : 11∣t) :
    Armed x (site 0) := by
  have v (i : Int) (hi : i<13) : x i=bit (47+(i-site 0)) := by
    rw [Key.base h _ (by unfold Key.address gate Focus.station;omega)]
    obtain ⟨l,rfl⟩ := b
    exact same (by unfold site Key.address gate Focus.station;omega)
  refine ⟨fun i l => v i (by unfold site at l;omega),?_⟩
  change Center.Reverse.word x 9 4 = 8
  rw [Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,
    Center.Reverse.word,v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  decide

def edit := Copy.flip (run (board q k j e s u) (contact q s)) (pin q s)

theorem opened (w : k≤j+1) :
    Key.Open (edit q k j e s u) (Focus.station (contact q s)) true := by
  apply Key.preserved (arrival q k j e s u w)
  intro i l
  rw [edit,Copy.flip,pin,if_neg (by omega)]

theorem veto (w : k≤j+1) :
    Column.Heartbeat.intact (edit q k j e s e) ∧ ∀ t,run (edit q k j e s e) t 2=pulse (contact q s+t) := by
  have h : ¬rings (edit q k j e s e) := by
    rw [edit,pin,Key.diagnostic (starts q k j e s _ w) (arrival q k j e s _ w)]
    exact fun f => f (report q k j e s w).rings
  have a := rhythm (prepared (opened q k j e s e w) (aligned q s)) h
  refine ⟨a.1,fun t => ?_⟩
  have b := aligned q s
  rw [a.2.1,pulse,pulse,show (contact q s+t)%11=(t+7*0)%11 by omega]

theorem force (w : k≤j+1) :
    breaks (edit q k j e s (e+2^k)) (delay (contact q s)) := by
  have h := opened q k j e s (e+2^k) w
  apply missing (prepared h (aligned q s))
  rw [show delay (contact q s)+1=3+26*(Focus.station (contact q s)+2)
    by unfold delay Focus.station;omega]
  apply Key.posted h
  change edit q k j e s (e+2^k) (pin q s)=true
  rw [edit,Copy.flip,if_pos rfl,cold q k j e s w]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
