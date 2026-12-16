import Rule30.CompassGrowthCounterRacePairTagShiftEchoScale

/-!
Reuse the same site-8 clock with a longer preparation. Install
the first port's strip after that preparation. No second or third
copy of the bits occurs on the initial row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
open Payload (span port used baseRow)

abbrev Stream := Payload.Stream
open Column (line)

def board (n m c : Nat) (b : Bool) (v : Stream) :=
  Payload.load (run (baseRow n m b) (steps c)) (port n m) (Payload.strip m v) (span m)

def station (n m c k : Nat) := port n m+↑(delay c*k)

def ready (n m c : Nat) (b : Bool) (v : Stream) :=
  room n m c ∧ ∀k≤2,∀t<span m,used t →
    run (board n m c b v) (delay c*k+t) (station n m c k)=run (board n m c b v) t (port n m)

def active (m c : Nat) (b : Bool) (t : Nat) := b=true ∨ t<stopTime m c
def turn (c : Nat) (b : Bool) (t : Nat) := b && decide (delay c≤t)

variable {n m c t : Nat} {v : Stream} {b : Bool}

theorem blank (a : room n m c) (b : Bool) (v : Stream) :
    Payload.clear (board n m c b v) (port n m) := by
  intro q l
  rw [board,Payload.region _ _ _ _ _ (.inr l),baseRow,Payload.core_field,←run_add]
  apply high_blank
  unfold port block at l
  unfold room block at a
  unfold stopAt Race.head amount Payload.phaseIn steps
  omega

theorem setup (a : sufficient n m c) (b : Bool) (v : Stream) : ready n m c b v := by
  have h := Payload.power (blank a.1 b v) a.2
  exact ⟨a.1,fun k _ _ l _ => Payload.arrive (Payload.multiple h k) l⟩

theorem shared (n m c : Nat) (b : Bool) (v : Stream) (t : Nat) (q : Int)
    (h : q+↑(steps c+t:Nat)≤44*↑(block n)+256) :
    run (board n m c b v) t q=run (Payload.boardFor n m b v) (steps c+t) q := by
  rw [Payload.common_row _ _ _ _ _ _ h,run_add]
  apply light_cone
  intro i _ l
  apply Payload.region
  unfold port;omega

theorem high (a : room n m c) (v : Stream) :
    Beacon.Armed (run (board n m c true v) (delay c+7)) 0 := by
  have e := (rewind a).1
  have g := Payload.high_board (old a) v
  rw [←e,Nat.add_assoc] at g
  refine ⟨Stop.Wave.below g.live ?_,?_⟩
  · intro q l
    change q<13 at l
    exact shared _ _ _ _ _ _ _ (by unfold Payload.gap Payload.count at e;omega)
  rw [shared _ _ _ _ _ _ _ (by
    unfold Queue.Flare.terminal Queue.Flare.gate
    unfold Payload.gap Payload.count at e;omega)]
  exact g.held

theorem column (a : room n m c) (v : Stream) (l : b=true ∨ t≤stopTime m c+11) :
    line (board n m c b v) t=line (Payload.boardFor n m b v) (steps c+t) := by
  obtain ⟨e,d,_⟩ := rewind a
  by_cases h : t≤stopTime m c+11
  · exact shared _ _ _ _ _ _ _ (by unfold Payload.stopTime close at d;omega)
  have y := l.resolve_right h
  subst b
  have p : delay c+10≤t := by unfold stopTime finalGroup at h;unfold delay;omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show delay c+7≤t by omega)
  rw [line,line,Column.column,Column.column,←Nat.add_assoc (steps c),←Nat.add_assoc (steps c),
    e,run_add,run_add _ (Payload.gap n m+7) u,
    Column.final_period (secure (high a v)) (by omega),
    Column.final_period (secure (Payload.high_board (old a) v)) (by omega)]

theorem clock (a : room n m c) (v : Stream) (l : active m c b t) :
    Payload.tick (board n m c b v) t=Payload.pulse t (turn c b t) := by
  obtain ⟨e,d,_⟩ := rewind a
  have p : Column.nine (line (board n m c b v)) t=
      Column.nine (line (Payload.boardFor n m b v)) (steps c+t) := by
    apply Column.nine_equal
    intro i h
    rw [column a v (l.imp_right (by omega)),Nat.add_assoc]
  rw [Payload.tick,p]
  change Payload.tick _ _=_
  rw [Payload.clock (old a) v (l.imp_right (by omega)),Payload.tilted,turn,←e,
    Payload.pulse,Payload.pulse,show (steps c+t)%11=t%11 by unfold steps;omega]
  simp

theorem alarms (a : room n m c) (v : Stream) :
    Column.shortFirst (line (board n m c false v)) (stopTime m c+1) ∧
    Column.first (line (board n m c false v)) (stopTime m c+8) := by
  have e := (rewind a).2.1
  have z := Payload.alarm (old a) v
  have f (t : Nat) (l : t≤stopTime m c+1) :
      Column.eight (line (board n m c false v)) t=
        Column.eight (line (Payload.boardFor n m false v)) (steps c+t) := by
    apply Center.words_equal
    intro i h
    simp [column (b:=false) a v (t:=t+i) (.inr (by omega)),Nat.add_assoc]
  have g (t : Nat) (l : t≤stopTime m c+8) :
      Column.four (line (board n m c false v)) t=
        Column.four (line (Payload.boardFor n m false v)) (steps c+t) := by
    rw [Column.four,Column.four,column a v (.inr (by omega)),column a v (.inr (by omega)),
      column a v (.inr (by omega)),column a v (.inr (by omega))]
    simp [Nat.add_assoc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [f _ (by omega),←Nat.add_assoc,e];exact z.1.1
  · intro t l
    rw [f _ (by omega)];exact z.1.2 _ (by omega)
  · rw [g _ (by omega),←Nat.add_assoc,e];exact z.2.1
  intro t l
  rw [g _ (by omega)];exact z.2.2 _ (by omega)

theorem silent (a : room n m c) (v : Stream) (t : Nat) :
    Column.eight (line (board n m c true v)) t≠165 ∧
    Column.four (line (board n m c true v)) t=false := by
  have f : Column.eight (line (board n m c true v)) t=
      Column.eight (line (Payload.boardFor n m true v)) (steps c+t) := by
    apply Center.words_equal
    intro i h
    simp [column (b:=true) a v (t:=t+i) (.inl rfl),Nat.add_assoc]
  rw [f,Column.four,column a v (.inl rfl),column a v (.inl rfl),column a v (.inl rfl),
    column a v (.inl rfl)]
  simpa [Column.four,Nat.add_assoc] using Payload.silent (old a) v (steps c+t)

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
