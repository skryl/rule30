import Rule30.CompassGrowthCounterRaceImpulsePlan

/-!
The leading debit taps advance east at half speed. The
rightmost impulse discrepancy catches exactly the Y-th
one. After that the same taps sample the freshly launched
front on the next quotient and its successors.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (Board Room spot)
open Rebound (Front pin scan)

variable {l : Layout} {b : Board} {x m i k s : Nat} {f : Bool}

theorem validPin (l : Layout) (i : Nat) :
    l.dock+(spot l.x i+29)=l.base+pin i := by
  rw [spot,Int.add_assoc,Rebound.outPin,Layout.dock];omega

theorem Valid.ray (a : Valid l) (h : s≤l.day) {j : Int} (p : l.ray+↑s<j) :
    l.row s j=run ether s j := by
  have g := a.bounds.1
  have u : l.low<l.ray := by unfold Layout.low right Layout.ray;omega
  rw [a.above _ (by omega),l.aim.2 s h _ p]

theorem Valid.opening (a : Valid l) : l.read 0 (Grid.east l.x+14)=false := by
  rw [Layout.read,panel,a.ray (Nat.zero_le _) (by
    unfold Layout.ray Layout.pin Layout.day Layout.dock pin;omega),periodic]
  rw [Queue.Flare.same (j:=26) (by unfold Layout.dock Layout.base;omega)]
  decide

theorem Valid.leading (a : Valid l) (v : i≤l.y) :
    l.read (slow i) (spot l.x i+29)=decide (i=l.y) := by
  rw [Layout.read,panel,validPin]
  by_cases e : i=l.y
  · subst i
    rw [decide_eq_true rfl]
    exact a.cancel.1
  rw [a.ray (by unfold slow Layout.day;omega)
    (by unfold Layout.ray Layout.pin Layout.day pin slow;omega),periodic,
      decide_eq_false e,Queue.Flare.same (j:=10) (by unfold Layout.base slow pin;omega)]
  decide

theorem Valid.neighbor (a : Valid l) (v : i≤l.y) :
    l.read (slow i) (spot l.x i+29+1)=true := by
  rw [Layout.read,panel,←Int.add_assoc,validPin,a.ray
    (by unfold slow Layout.day;omega)
    (by unfold Layout.ray Layout.pin Layout.day slow pin;omega),periodic,
    Queue.Flare.same (j:=11) (by unfold Layout.base slow pin;omega)]
  decide

def field (l : Layout) (b : Board) (m s : Nat) :=
  panel l.dock (l.frame (l.fast (b.date 0 m+s)))

theorem Plan.follow (p : Plan l b) (h : l.day≤l.fast (b.date 0 m)) (r : Room b 0 m)
    (s : Nat) : Front m s (field l b m s) := by
  have g := p.flight (t:=l.fast (b.date 0 m+s)) (by unfold Layout.fast at *;omega)
  have u := p.joined
  have d := p.divisible
  have v := r.bound
  have e : Queue.Flare.center (Rebound.site l.length) (18+l.fast (b.date 0 m+s))=
      l.dock+Queue.Flare.center (Rebound.site m) (18+s) := by
    rw [Rebound.frontSite,Rebound.frontSite]
    unfold Layout.dock Layout.base Layout.length Layout.fast Layout.delay Grid.east Board.date
    omega
  unfold Front Queue.Flare.Wave at *
  rw [e,show (18+l.fast (b.date 0 m+s))%26=(18+s)%26 by
    unfold Layout.fast Layout.delay Board.date;omega] at g
  constructor
  · intro j l
    rw [field,panel,g.1 _ (by omega)]
    apply Queue.Flare.same
    unfold Queue.Flare.phase Layout.fast Layout.delay Board.date
    omega
  rw [Center.words_equal (x:=field l b m s)
    (y:=l.frame (l.fast (b.date 0 m+s)))
    (b:=l.dock+Queue.Flare.center (Rebound.site m) (18+s))
    (fun _ _ => by simp only [field,panel,Int.add_assoc])]
  exact g.2

theorem Plan.observed (p : Plan l b) (s : Nat) (h : b.date 0 m+s≤b.alarm)
    (j : Int) (u : 0≤j) :
    l.read (l.fast (b.date 0 m+s)) j=field l b m s j := by
  have e := p.inside
  have v := p.clear
  exact p.above _ (by
    unfold Layout.low right Layout.dock Layout.base Grid.east Layout.fast
    unfold Layout.close Layout.fast at v
    omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
