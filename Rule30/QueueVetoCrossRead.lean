import Rule30.QueueVetoCrossBit

/-! On every valid command row at the selected rank with the
common header, the same wait reveals the complemented head at the
crossing. No restriction on the rest of the candidate queue. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Queue.Binary (bits)

theorem trialExact {w u : Word} {m k : Nat} {x : Row}
    (p : parse (b.clock w) m x k u=true)
    (e : ∀ j>(b.clock w).d, x j=(b.clock w).x j)
    (s : Nat) (i : Int) (l : b.baseClock.tap (k+1)≤i) :
    frame x s i=frame (b.trial k u) s i := by
  let n := age k u
  let r := bits (b.clock w) m k u
  let h := (b.clock w).offset n r
  have q := b.trialParse w m k u
  apply Ruler.same (a:=b.baseClock.tap (k+1)) _ _ _ l
  intro j h'
  by_cases g : j≤(b.clock w).d
  · have f : (b.clock w).tap r<j := by
      rw [tap_eq]
      exact Int.lt_of_lt_of_le
        (b.baseClock.decreasing (show k+1<r by unfold r bits;omega)) h'
    exact (((b.clock w).band x ((b.clock w).row h) r).mp p _ f g).trans
      ((((b.clock w).band (b.trial k u) ((b.clock w).row h) r).mp q _ f g)).symm
  rw [e _ (by omega),trialHeader _ w _ _ _ (by omega)]

theorem delayed {w u : Word} {m t : Nat} {x : Row} :
    b.Delayed w m x t b.index u ↔
      ∀ i, b.pin≤i → i≤(b.clock w).d → frame (b.trial b.index u) (t-b.tick w) i=x i := by
  constructor
  · rintro ⟨y,p,e,g⟩ i l r
    rw [←b.trialExact p e _ _ l,g i l r]
  exact fun h => ⟨b.trial b.index u,b.trialParse w m b.index u,b.trialHeader w b.index u,h⟩

theorem passed {w : Word} {t : Nat} (l : b.tick w≤t) :
    frame (b.trial b.index (b.tape w)) (t-b.tick w)=frame b.line t := by
  rw [trial,←moment,Clock.row]
  change frame (frame b.line (b.tick w)) _=_
  rw [←Ruler.add,Nat.add_sub_of_le l]

namespace Matches
variable {b} {w : Word} (g : b.Matches w)
include g

theorem contrast (u : Word) {t : Nat} (l : b.tick w≤t) :
    (frame (b.trial b.index u) (t-b.tick w) b.pin=frame b.line t b.pin ↔ u.headD true=b.good) ∧
    (∀i>b.pin, frame (b.trial b.index u) (t-b.tick w) i=frame b.line t i) := by
  obtain ⟨v,h⟩ := g.front
  rw [←b.passed l,h,pin,trialHead,trialHead,Bool.xor_right_inj]
  exact ⟨Iff.rfl,b.trialEast _ _ _ _⟩

theorem readback {u : Word} {m : Nat} {x : Row}
    (p : parse (b.clock w) m x b.index u=true)
    (e : ∀ j>(b.clock w).d, x j=(b.clock w).x j) :
    frame x (b.visit-b.tick w) b.pin=(!u.headD true) := by
  have h := g.interval
  have q := (g.contrast u (show b.tick w≤b.visit by omega)).1
  rw [crossing,bad] at q
  rw [b.trialExact p e _ b.pin (Int.le_refl _)]
  cases r : b.good <;> simp [r] at q ⊢ <;> exact q

end Matches
end Board
end Rule30.QueueVeto.Compare
