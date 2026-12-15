import Rule30.CompassGrowthCounterStopClock

/-!
The lower auxiliary bit that supplies the stationary alarm is
also the parity input for every live Y test. The physical zero
flag and the auxiliary bit together decide the exit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Ruler (frame same)
open Tally (Board)
open Pulse (Path)

variable (q : Track) (y : Nat)

def Live (q : Track) (z : Row) (o : Bool) (s : Nat) :=
  let r := q.ray 0
  Path z r (q.d.tip s) true ∧ z r=o ∧
    z (r+2)=decide (s=q.finish 0) ∧ frame z 1 r=(o ^^ z (r+2))

theorem gate {j s : Nat} {o : Bool} (h : Valid q y (.move j o s)) :
    Live q (row q y (.move j o s)) o s := by
  let z := row q y (.move j o s)
  let t := q.d.tape.deeper 0
  let b := launch y j o-1
  let a := q.finish 0-s
  have lo : 0<s := Nat.lt_of_lt_of_le (q.bounds 0).1 h.1
  have hi : s≤q.finish 0 := h.2.1
  have valid : a≤t.cap := by
    change q.d.finish 0-s≤q.d.cap 0
    unfold Deck.finish
    omega
  have r : t.r=q.ray 0 := rfl
  have e : launch y j o=b+1 := by unfold b launch;omega
  have k : Tally.parity b=o := by
    cases o <;> simp [Tally.parity,b,launch] <;> omega
  have g : ∀ i≥q.ray 0, z i=t.row a b i := by
    rw [show z=row q y (.move j o s) from rfl,row,time,e]
    exact q.d.agrees 0 b lo hi
  have pulse : t.pulse a=q.d.tip s := by
    change q.d.tape.e.site-2*↑(q.finish 0)+2*↑a=q.d.tape.e.site-2*↑s
    unfold a
    omega
  have w := t.marker valid b
  rw [r,pulse] at w
  have u := w.order
  have c : z (q.ray 0)=o := (g _ (Int.le_refl _)).trans ((t.literal valid b).trans k)
  refine ⟨⟨u,(g _ (by omega)).trans w.first,(g _ (by omega)).trans w.second,
    fun i l v => (g i (by omega)).trans (w.gap i l v)⟩,c,?_,?_⟩
  · change z (q.ray 0+2)=_
    rw [g _ (by omega),←r,(t.wires valid b).1,Tally.flag]
    exact decide_eq_decide.mpr (by unfold a;omega)
  change frame z 1 (q.ray 0)=(o ^^ z (q.ray 0+2))
  rw [←c,same g 1 _ (Int.le_refl _),g _ (Int.le_refl _),g _ (by omega),←r,t.write valid]

theorem selector {j s : Nat} (h : Valid q y (.move j false s)) :
    row q y (.move j false s) (q.aux 0)=(!odd y) := by
  let t := q.d.tape.deeper 1
  let a := q.d.finish 1-s
  let b := y+2*j
  have lo : 0<s := Nat.lt_of_lt_of_le (q.bounds 0).1 h.1
  have hi : s≤q.d.finish 1 := Nat.le_trans h.2.1 (Nat.succ_le_succ (q.d.longer _))
  have valid : a≤t.cap := by
    change q.d.finish 1-s≤q.d.cap 1
    unfold Deck.finish
    omega
  have e : q.period 0*launch y j false=q.d.period 1*(b+1) := by
    change q.d.period 0*launch y j false=q.d.period (0+1)*(b+1)
    rw [q.d.double]
    simp [launch,b,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have g : Tally.parity b=(!odd y) := by
    by_cases m : y%2=1 <;> simp [Tally.parity,b,odd,m] <;> omega
  rw [row,time,e]
  exact ((q.d.agrees 1 b lo hi) _ (Int.le_refl _)).trans ((t.literal valid b).trans g)

def read (z : Row) :=
  let s := q.measure z 0
  state (z (q.ray 0)) (!z (q.aux 0)) (odd (s-q.start 0))
    ((q.finish 0-s)/2) ((s-q.start 0)/2)

def exit (z : Row) := !z (q.ray 0) && !z (q.aux 0) && z (q.ray 0+2)
def delayFrom (z : Row) :=
  delay q (z (q.ray 0)) (!z (q.aux 0)) (z (q.ray 0) ^^ frame z 1 (q.ray 0))

theorem live_read {z : Row} {o : Bool} {s : Nat} (g : Live q z o s) :
    q.measure z 0=s := by
  let r := q.ray 0
  let w := q.d.tip s
  let k := (w-r-1).toNat
  have a := g.1
  have u : r<w := a.order
  have t : w=q.d.tape.e.site-2*↑s := rfl
  have e : Odometer.first (fun i => z (r+1+↑i)) (q.distance 0)=k := by
    apply Tally.found
    · change k≤(q.d.tape.e.site-r).toNat
      unfold k
      omega
    · rw [show r+1+↑k=w by unfold k;omega];exact a.first
    intro i hi
    exact a.gap _ (by change r<r+1+↑i;omega) (by change r+1+↑i<w;unfold k at hi;omega)
  unfold Track.measure
  unfold r at e
  rw [e]
  change ((q.d.tape.e.site-r).toNat-(k+1))/2=s
  unfold k
  omega

theorem Live.transfer {q : Track} {z v : Row} {o : Bool} {s : Nat}
    (g : Live q v o s) (a : ∀ i≥q.ray 0, z i=v i) : Live q z o s := by
  have b := g.1.order
  refine ⟨⟨b,(a _ (by omega)).trans g.1.first,(a _ (by omega)).trans g.1.second,
    fun i l u => (a _ (by omega)).trans (g.1.gap i l u)⟩,
    (a _ (Int.le_refl _)).trans g.2.1,(a _ (by omega)).trans g.2.2.1,?_⟩
  rw [same a _ _ (Int.le_refl _),a _ (by omega)];exact g.2.2.2

theorem observe {j s : Nat} {o : Bool} (h : Valid q y (.move j o s))
    {z : Row} (a : ∀ i≥q.aux 0, z i=row q y (.move j o s) i) :
    read q z=report q y (.move j o s) ∧ delayFrom q z=cost q y (.move j o s) ∧
      (exit q z=true ↔ next q y (.move j o s)=.stop) ∧
      frame z 1 (q.ray 0)=(z (q.ray 0) ^^ z (q.ray 0+2)) := by
  have u : q.aux 0<q.ray 0 := q.d.tape.decreasing (Nat.lt_succ_self _)
  have g := gate q y h
  have c : Live q z o s := g.transfer (fun i hi => a i (by omega))
  rw [read,delayFrom,exit,c.2.2.2,c.2.1,c.2.2.1,live_read q c,(duration q y h).2]
  cases o
  · rw [a _ (Int.le_refl _),selector q y h]
    cases e : odd y <;> by_cases f : s=q.finish 0 <;> simp [report,next,delay,e,f]
  by_cases f : s=q.finish 0 <;> simp [report,state,next,delay,f]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
