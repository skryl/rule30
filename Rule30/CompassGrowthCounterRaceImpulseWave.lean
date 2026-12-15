import Rule30.CompassGrowthCounterRaceImpulse

/-!
The restoration creates the phase-25 front with only one
changed bit. The upper trace after contact is completely
determined by that fresh launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Stop (detector)
open Rebound (Front)
open Queue.Flare (bit)

def Layout.frame (l : Layout) (t : Nat) := run l.east t
def Layout.erased (l : Layout) := Growth.replace (l.row l.day) l.pin false

variable {l : Layout} {t : Nat}

theorem Layout.pattern (l : Layout) (k : Int) :
    run ether l.day (l.pin+k)=bit (10+k) := by
  rw [periodic];apply Queue.Flare.same
  unfold Layout.day Layout.pin Layout.base Rebound.pin
  omega

theorem Layout.off (l : Layout) : run ether l.day l.pin=false := by
  have g := l.pattern 0
  rw [Int.add_zero] at g
  rw [g];decide

theorem Layout.key (l : Layout) : Center.Reverse.word l.target (l.pin-1) 5=7 := by
  have b : l.target (l.pin-1)=true := by
    rw [Layout.target,Growth.replace,if_neg (by omega),show l.pin-1=l.pin+(-1) by omega,l.pattern]
    decide
  have v : l.target l.pin=true := if_pos rfl
  have g : l.target (l.pin+1)=true := by
    rw [Layout.target,Growth.replace,if_neg (by omega),l.pattern];decide
  have f : l.target (l.pin+2)=false := by
    rw [Layout.target,Growth.replace,if_neg (by omega),l.pattern];decide
  have w : l.target (l.pin+3)=false := by
    rw [Layout.target,Growth.replace,if_neg (by omega),l.pattern];decide
  simp only [Center.Reverse.word,Int.sub_add_cancel,b,v,g,
    show l.pin+1+1=l.pin+2 by omega,f,show l.pin+2+1=l.pin+3 by omega,w]
  rfl

theorem Valid.fresh (a : Valid l) : Front l.length l.day l.target := by
  have d := a.divisible
  unfold Front Queue.Flare.Wave
  rw [Rebound.frontSite,show 13+429*↑l.length-↑(l.day/2)=l.pin-1 by
    unfold Layout.length Layout.day Layout.pin Layout.base Rebound.pin;omega,
    show (18+l.day)%26=25 by unfold Layout.day;omega]
  constructor
  · intro i h
    rw [Layout.target,Growth.replace,if_neg (by omega),periodic]
    apply Queue.Flare.same
    unfold Queue.Flare.phase Layout.day Layout.pin Layout.base Rebound.pin
    omega
  rw [l.key]
  decide

theorem Valid.flight (a : Valid l) (h : l.day≤t) : Front l.length t (l.frame t) := by
  rw [Layout.frame,show t=l.day+(t-l.day) by omega,run_add,l.aim.1]
  exact a.fresh.after _

theorem Valid.clear (a : Valid l) (h : l.day≤t) {i : Int}
    (k : i<13+429*(l.length:Int)-↑(t/2)) : run l.east t i=run ether t i := by
  rw [periodic]
  exact (a.flight h).stock _ k

theorem Valid.zero (a : Valid l) : run l.west l.day l.pin=false := by
  obtain ⟨p,g,_⟩ := a.bounds
  unfold Layout.close at g
  rw [Layout.west,(under _).2 _ (by omega) _ (by unfold right;omega),l.off]

theorem Valid.cancel (a : Valid l) :
    l.row l.day l.pin=true ∧ l.erased=run l.west l.day ∧
      ∀i,i≠l.pin → l.erased i=l.row l.day i := by
  refine ⟨by rw [a.contact,Growth.replace,if_pos rfl],?_,fun _ h => if_neg h⟩
  funext i
  by_cases h : i=l.pin
  · rw [h,Layout.erased,Growth.replace,if_pos rfl,a.zero]
  rw [Layout.erased,Growth.replace,if_neg h,a.contact,Growth.replace,if_neg h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
