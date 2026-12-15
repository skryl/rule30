import Rule30.WatchHeadCanalEscort
import Rule30.WatchHeadCanalReturnSignal

/-! Allow the nearest completed station to change on each tick.
Only the finite interval from zero to the station needs checking,
because the quiet receiver supplies the western half. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Escort
open Fast (Clock)
open Compass.Pulse (Word)
open Watched.Control.Seven.Edge.Sound
open Frontier.Diagonal (bit fieldAt)

variable {c : Clock} {k gap t : Nat}

/-- A station may lie anywhere at or beyond head minus gap. -/
def Served (c : Clock) (k gap t : Nat) :=
  ∃n : Nat,c.tap (k+1)+↑t-↑gap≤41*↑n ∧
    ∀i : Int,0<i → i≤41*↑n → run c.x t i=bit (i-41*↑t)

theorem supported (l : Lower c.x 0 0) (q : Quiet c.x t) (s : Served c k gap t) :
    Along c k gap 0 t := by
  obtain ⟨n,e,r⟩ := s
  intro i v
  rw [Int.zero_add]
  by_cases a : 0<i
  · exact r _ a (by omega)
  obtain ⟨j,h⟩ : ∃j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
  rw [h,q.lower l,Int.zero_sub,fieldAt]

theorem lost {q : CTS.Program} {w z : Word} (l : Lower c.x 0 0)
    (e : c.E=Binary.age 0 z) (v : Flare.Focus.Path.live q z k)
    (s : Flare.Focus.Path.state q z k=Flare.Focus.cfg q (3*k) (true::w))
    (u : Binary.emit q k true≠[]) (a : gap+4≤w.length)
    (silent : Quiet c.x (c.P*Binary.elapsed q z (k+1))) :
    ∃t,c.P*Binary.elapsed q z k≤t ∧ t<c.P*Binary.elapsed q z (k+1) ∧
      ¬Served c k gap t := by
  obtain ⟨t,g,b,r⟩ := interrupted e v s u a 0
  exact ⟨t,g,b,fun d => r (supported l (fun i h => silent _ (by omega)) d)⟩


theorem recede (h : Along c k gap 0 t) (d s : Nat) (l : d≤s) :
    Along c k (gap+2*s) 0 (t+d) := by
  induction d generalizing s with
  | zero =>
    intro i p
    exact h _ (by omega)
  | succ d ih =>
    have a := ih (s-1) (by omega)
    intro i p
    rw [←Nat.add_assoc t d,run,Rule30.step,a _ (by omega),a _ (by omega),a _ (by omega)]
    let j := 0+i-41*↑(t+d:Nat)
    have z : localRule (bit (j-1)) (bit j) (bit (j+1))=bit (j+ -40-1) :=
      Frontier.Diagonal.plate.rule j
    rw [show 0+(i-1)-41*↑(t+d:Nat)=j-1 by unfold j;omega,
      show 0+(i+1)-41*↑(t+d:Nat)=j+1 by unfold j;omega,z]
    congr 1
    unfold j
    omega


/-- There are arbitrarily long consecutive outages as the suffix at
write time grows. A permanent bounded gap even once per heartbeat
is therefore too strong. -/
theorem outage {q : CTS.Program} {w z : Word} (l : Lower c.x 0 0)
    (e : c.E=Binary.age 0 z) (v : Flare.Focus.Path.live q z k)
    (s : Flare.Focus.Path.state q z k=Flare.Focus.cfg q (3*k) (true::w))
    (u : Binary.emit q k true≠[]) (d : Nat) (a : gap+2*d+5≤w.length)
    (silent : Quiet c.x (c.P*Binary.elapsed q z (k+1))) :
    ∃r,c.P*Binary.elapsed q z k≤r ∧ r+d<c.P*Binary.elapsed q z (k+1) ∧
      ∀i≤d,¬Served c k gap (r+i) := by
  let j := k+1+(gap+2*d)
  let A := c.P*Binary.elapsed q z k
  have y := writeTime c q k (gap+2*d+1) w u (by omega)
  rw [show k+1+(gap+2*d+1)=j+1 by unfold j;omega,Nat.pow_succ,←Nat.mul_assoc] at y
  have h : d<c.P*2^j := Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (show d≤j by unfold j;omega) Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_left _ c.positive)
  have len : A+d+c.P*2^j+22<c.P*Binary.elapsed q z (k+1) := by
    rw [elapsedWrite e v s,Nat.mul_add]
    unfold A
    omega
  apply Classical.byContradiction
  intro f
  have cover : ∀t,A+d≤t → t≤A+d+c.P*2^j+22 → Along c k (gap+2*d) 0 t := by
    intro t p b
    apply Classical.byContradiction
    intro r
    apply f
    refine ⟨t-d,by unfold A at p;omega,by omega,?_⟩
    intro i g m
    have closed := supported l (fun h w => silent h (by omega)) m
    have z := recede closed (d-i) d (by omega)
    rw [show t-d+i+(d-i)=t by omega] at z
    exact r z
  exact Nat.lt_irrefl _ (limit cover)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Escort
