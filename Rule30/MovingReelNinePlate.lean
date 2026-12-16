import Rule30.MovingReelNineTrain

/-!
Use the arbitrary binary timing word unchanged and in order.
Complete the fixed width with low blocks. Only the final report
depends on the separate veto input.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Nine (initialIndex index extent)
open DoubleRelay.Bobbin.Track.Timing (ones)
open Sieve (field)
open Horn (Open Live)

def pad (e : Word) (m : Nat) := List.replicate (initialIndex e m-e.length) false
def timing (e : Word) (m : Nat) := e++pad e m
def board (b : Bool) (e : Word) (m : Nat) := field (train [!b]) 0 (tape (timing e m))
def arrival (b : Bool) (e : Word) (m : Nat) := run (board b e m) (88*index e m)

variable {e u w : Word} {m i t k : Nat} {b : Bool}

theorem length (e : Word) (m : Nat) : (timing e m).length=initialIndex e m := by
  rw [timing,List.length_append,pad,List.length_replicate]
  unfold initialIndex extent;omega

theorem price (e : Word) (m : Nat) : cost (timing e m)=index e m := by
  rw [cost,length,index]
  simp [timing,pad,ones,List.filter_replicate]

theorem prepared (b : Bool) (e : Word) (m : Nat) :
    Live (board b e m) (field (train [!b]) 0 (tape (timing e m))) := .inl rfl

theorem reached (b : Bool) (e : Word) (m : Nat) :
    Live (arrival b e m) (train [!b]) := by
  have h := after (prepared b e m) (loaded _)
  rw [time,price] at h
  exact h

theorem requested (b : Bool) (e : Word) (m i : Nat) (l : t<3) :
    atPin (board b e m) i t=true ↔ b=false ∧ i=index e m := by
  by_cases h : i<index e m
  · rw [low (prepared b e m) (loaded _) (by rw [price];exact h) l]
    simp [show i≠index e m by omega]
  have g := allPins (reached b e m) (i-index e m) l
  rw [atPin,arrival,←run_add,show 88*index e m+(88*(i-index e m)+t)=88*i+t by omega] at g
  rw [atPin,g]
  by_cases q : i=index e m
  · subst i;simp
  rw [List.getElem?_eq_none (by rw [List.length_singleton];omega)]
  simp [q]

theorem exactTime (b : Bool) (e : Word) (m t : Nat) :
    lit (run (board b e m) t) ↔ b=false ∧ t=88*index e m+22 := by
  by_cases h : t<88*index e m
  · exact iff_of_false (dark (prepared b e m) (loaded _) _ (by rw [price];exact h)) (by omega)
  have d := allTimes (reached b e m) (t-88*index e m)
  rw [arrival,←run_add,Nat.add_sub_of_le (by omega)] at d
  rw [d]
  constructor
  · rintro ⟨i,q,r⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Bool.not_eq_true'] at q
      exact ⟨q,by omega⟩
    | succ i => simp at q
  rintro ⟨rfl,r⟩
  exact ⟨0,rfl,by omega⟩

theorem changed (e : Word) (m : Nat) (l : t<3) (h : t+k≤22) :
    ¬lit (run (edit (arrival false e m) t) k) :=
  cutPin (y:=field Gauge.base 0 pairOff) (reached false e m)
    (Horn.fresh.opened.field _ _) l h

theorem input (b : Bool) (u : Word) (c : Bool) (w : Word) (m : Nat) :
    let e := u++c::w
    let z := board b e m
    let d := letters z (cost u)
    d=c ∧ Live (run z (88*(cost u+(1+d.toNat))))
      (field (train [!b]) (8*u.length+8) (tape (w++pad e m))) := by
  have q := prepared b (u++c::w) m
  rw [timing,List.append_assoc,List.cons_append] at q
  simpa only [Nat.zero_add] using record q (loaded _)

end Rule30.MovingReel.Nine
