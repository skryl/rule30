import Rule30.CompassGrowthCounterRaceRelayAdvance

/-!
Agreement from the initial row, without reinitializing any
walker. An observed source configuration is reached by the
same source iteration and on the same physical trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open ForwardLoom.Scale (detector)

def boot := mark .down (draining 0)

structure Visit (p : Int) (z : Row) (y t : Nat) (c : State) (a : Teams) : Prop where
  source : ∃ k,iterateSource single (down y 0) k=c
  station : watch p boot z t=mark c.pc a
  current : At p c a (run z t)

variable {p : Int} {z : Row} {y q t k i m n : Nat} {b : Bool}
  {c c' : State} {a a' : Teams}

private theorem last_step (c : State) (k : Nat) :
    iterateSource single c (k+1)=single (iterateSource single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (single c)

theorem Visit.step (v : Visit p z y t c a) (live : c.pc≠.stop) (e : single c=c')
    (g : Follows p c.pc a (run z t) c'.pc a' k) : Visit p z y (t+k) c' a' := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨r,l⟩ := v.source
    exact ⟨r+1,by rw [last_step,l,e]⟩
  · rw [plus,v.station,g.actual]
  obtain ⟨u,b,r,f,_⟩ := v.current.advance (fun h => live ((Relay.live _).mp h))
  rw [e] at r f
  obtain ⟨act,d,l⟩ := r
  obtain ⟨other,j,h⟩ := g
  rw [d] at j
  cases j
  rw [run_add,←h,l]
  exact f

theorem visits (h : n≤m) (l : i≤amount n b) :
    Visit (port m n) (physical m n b) (amount n b) (11*i)
      (down (amount n b) i) (draining i) := by
  induction i with
  | zero => exact ⟨⟨0,rfl⟩,rfl,.down h l⟩
  | succ i ih =>
    have u : i<amount n b := by omega
    have r := (ih (by omega)).step (fun e => by cases e) (down_step u) (drain_read i (positive u))
    have w := r.step (fun e => by cases e) (credit_step _ _) (drain_write i (credit u))
    rwa [show 11*i+1+10=11*(i+1) by omega] at w

theorem nextPair {s : Phase} (v : Visit p z y t (back s q i) (checking q i))
    (l : i<q) : Visit p z y (t+11) (back (flip s) q (i+1)) (checking q (i+1)) := by
  have r := v.step (fun h => by cases h) (back_step _ l) (back_read _ _ _ l)
  have w := r.step (fun h => by cases h) (give_step _ _ _) (back_write _ _ _ _ _)
  rwa [show t+1+10=t+11 by omega] at w

theorem testing (h : n≤m) (l : i≤amount n b) :
    Visit (port m n) (physical m n b) (amount n b) (epoch (amount n b) i)
      (back (decision i) (amount n b) i) (checking (amount n b) i) := by
  induction i with
  | zero =>
    have r := visits h (b:=b) (Nat.le_refl _)
    exact r.step (fun e => by cases e) (empty_step _) (drain_zero _ (last h))
  | succ i ih =>
    have r := nextPair (ih (by omega)) (by omega)
    rwa [epoch_next,turn] at r

theorem halting (h : n≤m) :
    Visit (port m n) (physical m n true) (amount n true) (finish (amount n true))
      (stop (amount n true)) (writing (amount n true)) := by
  have r := testing h (b:=true) (Nat.le_refl _)
  rw [decision,parity_amount,Bool.not_true] at r
  rw [show finish (amount n true)=epoch (amount n true) (amount n true)+1 by
    unfold finish epoch;omega]
  exact r.step (fun e => by cases e) (stop_step _) (back_zero _ (.test false) _ _)

theorem continuing (h : n≤m) :
    Visit (port m n) (physical m n false) (amount n false) (finish (amount n false))
      (bonus true (amount n false)) (writing (amount n false)) := by
  have r := testing h (b:=false) (Nat.le_refl _)
  rw [decision,parity_amount,Bool.not_false] at r
  rw [show finish (amount n false)=epoch (amount n false) (amount n false)+1 by
    unfold finish epoch;omega]
  exact r.step (fun e => by cases e) (grow_step _) (back_zero _ (.test true) _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
