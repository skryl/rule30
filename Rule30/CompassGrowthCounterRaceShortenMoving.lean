import Rule30.CompassGrowthCounterRaceShorten

/-!
For k = 123 + 143n the cold residue is six. In that family
the moving bits are different but the adjacent inner bit
agrees. At the read time a single local edit therefore
suffices throughout the cone of the earlier Y-zero test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
open Queue.Flare (bit)

def small (n : Nat) := 123+143*n
def moment (p k : Nat) := sampleTime p 2 (distance k)
def location (k : Nat) := site (distance k)

variable {p k y n : Nat}

theorem coords (p k : Nat) (h : 13≤k) :
    tip p k+↑(moment p k)=location k := by
  unfold tip ray moment sampleTime location site distance visit;omega

theorem innerShort (p n : Nat) :
    run (row p (small n)) (moment p (small n)) (location (small n)-1)=
      (charge 76 ^^ charge 100) := by
  have s : 13≤small n := by unfold small;omega
  have l : Cancel.meet p≤moment p (small n) := by
    unfold moment sampleTime visit Cancel.meet;omega
  have g : moment p (small n)≤visit p (2+small n) := by
    unfold moment sampleTime distance small visit;omega
  have b := coords p (small n) (by unfold small;omega)
  have e : location (small n)-1=ray p (2+small n)-1+↑(moment p (small n)) := by
    unfold tip at b;omega
  rw [exposed _ _ l g (by omega) (by unfold location site;omega),e,inner,
    Feedback.same (i:=index ..) (j:=76) (by unfold index ray visit base small;omega),
    Feedback.same (i:=index p (2+small n) (moment p (small n))) (j:=100) (by unfold index ray moment sampleTime distance visit base small;omega)]

theorem innerLong (p : Nat) (h : small n<y) :
    run (row p y) (moment p (small n)) (location (small n)-1)=bit 100 := by
  have s : 13≤small n := by unfold small;omega
  have l : Cancel.meet p≤moment p (small n) := by
    unfold moment sampleTime visit Cancel.meet;omega
  have g : moment p (small n)≤visit p (2+y) := by
    unfold moment sampleTime distance visit;omega
  have b : ray p (2+y)+↑(moment p (small n))<location (small n)-1 := by
    unfold ray moment sampleTime location site distance visit;omega
  rw [exposed _ _ l g (by unfold tip;omega) (by unfold location site;omega),
    higher _ _ _ b,periodic]
  apply Queue.Flare.same
  unfold moment sampleTime location site distance visit base small;omega

theorem near (p : Nat) (h : small n<y) :
    let k := small n
    let t := moment p k
    let w := overwrite (run (row p y) t) (distance k)
    ∀ j≥location k-1,run (cut p y k) t j=w j := by
  have l : 13≤small n := by unfold small;omega
  have b := coords p _ l
  have u := covers p h
  dsimp only
  intro j g
  rw [overwrite,Growth.replace,show site (distance (small n))=location (small n) from rfl]
  by_cases f : j=location (small n)-1
  · subst j
    rw [if_neg (by unfold location;omega),u _ _ (by omega),innerShort,innerLong p h]
    decide +kernel
  by_cases e : j=location (small n)
  · subst j
    rw [if_pos rfl,u _ _ (by omega)]
    have a := seen (Sum.start p (small n))
      (d:=distance (small n)) (by unfold distance;omega)
    rw [decide_eq_true (by unfold distance;omega)] at a
    exact (by decide : ∀ a b : Bool,(a ^^ b)=true → a=(!b)) _ _ a
  rw [if_neg e]
  exact ((difference p h).after _).2 _ (by omega)

theorem beyond (p : Nat) (h : small n<y) (u : Nat) :
    let k := small n
    let t := moment p k
    let w := overwrite (run (row p y) t) (distance k)
    ∀ j≥location k-1+↑u,run w u j=run (row p k) (t+u) j := by
  have l := coords p (small n) (by unfold small;omega)
  dsimp only
  intro j g
  rw [←covers p h _ _ (by omega),run_add]
  apply light_cone
  exact fun _ _ _ => (near p h _ (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
