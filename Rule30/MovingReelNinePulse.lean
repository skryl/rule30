import Rule30.MovingReelNineCover

/-!
Eight cells suffice for the positive terminal. Three consecutive
highs appear at the single pin. The four-cell alarm first fires
22 ticks after the first high. Each individual pin edit prevents
that first report.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Horn (Open Live)
open Center.Reverse (word)
open Packet (Has evolve)
open Gauge (base sample)

def pulse : Row := fun j=>
  if -24≤j ∧ j≤ -17 then (0xbb:Nat).testBit (j+24).toNat else wall j
def target (b : Bool) := if b then base else pulse

def plate := word pulse (-24) 48
def scar (t : Nat) := evolve plate t ^^^ (2^(7-t))

theorem ready (b : Bool) : Open (target b) := by
  cases b
  · constructor
    · intro j h _
      rw [target,if_neg (by decide),pulse,if_neg (by omega)]
    intro j l
    rw [target,if_neg (by decide),pulse,if_neg (by omega),base,
      Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic,wall]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  exact Horn.fresh.opened

theorem packed : Has pulse (-24) 48 plate := fun _ h=>Center.word_bit _ _ h

variable {z : Row} {i t k : Nat}

theorem edited (l : t<3) : Has (edit pulse t) (-(24-↑t)) (48-2*t) (scar t) := by
  have p := packed.after t (m:=48-2*t) (by omega)
  intro j h
  rw [scar,Nat.testBit_xor,Nat.testBit_two_pow,p j h,edit,Sieve.flip,
    Rotor.Front.Pair.Compass.Growth.replace,show -((24:Int)-↑t)= -24+↑t by omega]
  split
  · rw [decide_eq_true (by omega)];simp_all
  rw [decide_eq_false (by omega)];simp

theorem triple (f : Live z pulse) (l : t<3) : run z t (-17)=true := by
  rw [agreement f (ready false) (by omega) _ (by decide),Gauge.cell (b:=24) packed
    (by omega) (by omega)]
  exact (by decide +kernel : ∀k : Fin 3,sample plate 24 k.val (-17)=true) ⟨t,l⟩

theorem firing (f : Live z pulse) : first z 22 := by
  have p (k : Nat) (h : k≤22) : lit (run z k) ↔ lit (sample plate 24 k) := by
    rw [←Gauge.seen (b:=24) packed (by omega) (by omega)]
    have d := agreement f (ready false) h
    rw [lit,lit,d _ (by decide),d _ (by decide),d _ (by decide),d _ (by decide)]
  constructor
  · rw [p 22 (by decide)]
    unfold lit
    decide +kernel
  intro k h
  rw [p k (by omega)]
  exact (by unfold lit;decide +kernel : ∀j : Fin 22,¬lit (sample plate 24 j.val)) ⟨k,h⟩

theorem sensitive (f : Live z pulse) (l : t<3) (h : t+k≤22) :
    ¬lit (run (edit z t) k) := by
  have d := altered f (ready false) h
  have q : run (edit z t) k (-2)=run (edit pulse t) k (-2) := d _ (by decide)
  change ∀j<6,run (edit z t) k j=run (edit pulse t) k j at d
  have g : ¬lit (run (edit pulse t) k) := by
    rw [Gauge.seen (edited l) (by omega) (by omega)]
    exact (by unfold lit;decide +kernel : ∀i : Fin 3,∀j : Fin 23,i.val+j.val≤22 →
      ¬lit (sample (scar i.val) (24-↑i.val) j.val)) ⟨t,l⟩ ⟨k,by omega⟩ h
  rw [lit,q,d _ (by decide),d _ (by decide),d _ (by decide)]
  exact g

theorem quiet (f : Live z base) : Bloom.Quiet z := by
  rcases f with r|r
  · rw [r];exact Gauge.safe
  exact Sieve.still r

theorem silence (f : Live z base) (i : Nat) (l : t<3) : atPin z i t=false := by
  have d : run z (88*i+t) (-17)=run base (88*i+t) (-17) := by
    rcases f with r|r
    · rw [r]
    have h : z=Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.mask 314 z := by
      funext j
      rw [Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.mask]
      split
      · exact r.1 _ (by omega)
      rfl
    rw [h,(Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Stamp.after
      r.2 _).1 _ (by decide),Gauge.phase]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same
      (by unfold Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.color;omega)
  rw [atPin,d,Gauge.phase,Rotor.Front.Pair.Compass.Queue.Flare.same
    (j:=246+(-17)+39*↑t) (by omega)]
  exact (by decide +kernel : ∀j : Fin 3,Rotor.Front.Pair.Compass.Queue.Flare.bit
    (246+(-17)+39*↑j.val)=false) ⟨t,l⟩

end Rule30.MovingReel.Nine
