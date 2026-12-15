import Rule30.CompassPerchRewind

/-!
The same local reading works on every period-155 mounted Queue,
after a finite computable initial segment. The fixed-ray reset
also applies to any splice, without a wall assumption.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open Queue (Splice panel launch skip)
open Queue.Tower (Tail Mount datum)

theorem powerRail (s : Splice) (k n : Nat) (r : Int)
    (a : s.tap k<r) (c : Nat) (b : s.E+n=2^k*c) :
    rail (s.row n) r=rail (datum s) r := by
  rw [←Queue.Tower.aligned s n,b]
  exact powers (Queue.Tower.origin s) _ _ (by rwa [Queue.Tower.sameTap]) _

theorem shifted (x : Row) (a : Nat) (j d : Int) :
    hit x a (d+j) ↔ hit (translate x d) a j := by
  simp only [hit_iff,Joint,←slide]
  have h (y : Row) : cross (translate y d) j=cross y (d+j) := by
    rw [←coupler,show translate (translate y d) j=translate y (d+j) by
      funext i;rw [translate,translate,translate,Int.add_assoc],coupler]
  simp only [h]

variable {p : Program} {w : Word} (m : Mount p w)

def back := m.b-29*↑((panel p).P*launch 0 w/2)
def threshold := (m.panelOf.tap 0-back m).toNat+631

theorem restored : Tail m.panelOf.u (back m) := by
  have g := Queue.Tower.aged m.deck 0
  rw [Nat.add_zero,m.deck.zero] at g
  change frame m.panelOf.u ((panel p).P*launch 0 w)=Queue.Tower.reference m.x m.d at g
  have a : 2*((panel p).P*launch 0 w/2)=(panel p).P*launch 0 w := by
    let a := Tally.period (Queue.data p).length
    change 2*(a*2^4*launch 0 w/2)=a*2^4*launch 0 w
    simp only [Nat.mul_assoc a,show (2:Nat)^4=16 by decide,Nat.mul_left_comm a 16]
    change 2*(16*_ / 2)=_
    omega
  apply rewind
  rw [a,g]
  exact m.tail

theorem readyAt (j : Nat) (h : threshold m≤j) :
    beam m.panelOf j+631≤back m := by
  have g := deep m.panelOf (j+1)
  unfold threshold at h
  unfold beam
  omega

theorem sensor (j t : Nat) (v : Word)
    (h : m.deck.row t=m.panelOf.deck j v) (u : threshold m≤j) :
    hit m.x ((panel p).P*(t+skip j false)) (m.d+beam m.panelOf j) ↔
    v.head?=some true := by
  rw [shifted,hit_iff]
  change Joint (m.deck.row (t+_)) _ ↔ _
  rw [m.deck.add,h,←head]
  exact (observe _ (restored m) j v (readyAt m j u)).1


theorem rowAt (i t : Nat)
    (h : launch 0 w+t=launch (3*i) (current p w i).tape) :
    m.deck.row t=m.panelOf.deck (3*i) (current p w i).tape := by
  rw [Queue.Splice.deck,←h]
  exact (Queue.Tower.aligned m.deck t).symm

theorem timeAt {i t : Nat} (v : m.Visit i t) :
    launch 0 w+t=launch (3*i) (current p w i).tape := by
  induction v with
  | start => rfl
  | @more i t a g f ih =>
    let s := m.panelOf
    let c := current p w i
    have step : current p w (i+1)=CTS.next c := by rw [current,Siren.add];rfl
    have l : c.tape≠[] := (m.steps c t (m.actual g).2).1.mp ⟨a,f⟩
    rw [step,show 3*(i+1)=3*i+3 by omega,←Nat.add_assoc,ih]
    change s.Move p.size _ (m.deck.row t) a at f
    rw [rowAt m i t ih] at f
    change s.Move p.size _ (s.deck (3*i) c.tape) a at f
    change launch (3*i) c.tape+_=_
    have e : c.phase=Queue.phase p (3*i) := by
      obtain ⟨n,v⟩ := arrives p w i l
      have z : (current p w i).phase.val=i%p.size := by rw [(linked v).1,phase]
      apply Fin.ext
      change (current p w i).phase.val=_
      rw [z]
      simp only [Queue.phase,show 3*i/3=i by omega]
    obtain ⟨k,v⟩ := c
    dsimp only at l e f ⊢
    subst k
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [(s.move m.enabled ..).mp f,(Queue.crossed ..).2]
      cases b <;> simp [Queue.production,CTS.next]

theorem incoming {i t : Nat} (v : m.Visit i t) (u : threshold m≤3*i) :
    hit m.x ((panel p).P*(t+skip (3*i) false)) (m.d+beam m.panelOf (3*i)) ↔
    (current p w i).tape.head?=some true :=
  sensor m _ _ _ (rowAt m _ _ (timeAt m v)) u


/-- At every nominal singleton past the calibration cut the same
positive word is present. The assertion needs no visit. -/
theorem counterfeit (j t : Nat)
    (h : launch 0 w+t=launch j [true]) (u : threshold m≤j) :
    hit m.x ((panel p).P*(t+skip j false)) (m.d+beam m.panelOf j) := by
  have z : m.deck.row t=m.panelOf.deck j [true] := by
    rw [Queue.Splice.deck,←h]
    exact (Queue.Tower.aligned m.deck t).symm
  exact (sensor m _ _ _ z u).mpr rfl

theorem blankRail (j t : Nat) (r : Int)
    (h : launch 0 w+t=2^j) (u : m.deck.tap j<r) :
    rail (frame m.x ((panel p).P*t)) (m.d+r)=rail m.panelOf.u r := by
  rw [←show rail ((m.deck).row t) r=rail (frame m.x ((panel p).P*t)) (m.d+r) by
    funext i k
    change frame (frame (translate m.x m.d) _) i _=_
    rw [←slide,←slide,rail,translate,Int.add_assoc]
    rfl]
  exact powerRail _ _ _ _ u 1 (by rw [Nat.mul_one];exact h)

end Rule30.Rotor.Front.Pair.Compass.Perch
