import Rule30.CouplerFlareMark

/-! The fixed station rejects its first data low, returns to rest,
opens, and waits through the actual generation of the marker. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

open Resend (arrival scan sample opened data)
variable (n : Nat) (b : Bool)

def gateAt (j : Nat) := decide (j<2)
def dataAt (j : Nat) := decide (j≠1 ∧ j≠111)

private theorem counted : scan gateAt dataAt 0 112 (bits true)=true := by decide +kernel

theorem samples (j : Nat) (h : j≤111) :
    sample (board n true) (site n) j (gateAt j) (dataAt j) := by
  have p := Resend.checked (ready n true) (top n true) counted j (by omega)
  rwa [Nat.zero_add] at p

theorem closed : Port.firstDouble (board n true) (site n) 111 := by
  refine ⟨(samples n 111 (by decide)).2,?_⟩
  intro j hj p
  have a := (samples n j (by omega)).2
  have g := a.1.symm.trans p.1
  have d := a.2.symm.trans p.2
  simp only [gateAt,dataAt,decide_eq_false_iff_not] at g d
  omega

theorem contacts (t : Nat) (h : t≤1230) :
    (arrival (run (board n true) t) (site n) ↔ t=20 ∨ t=1230) ∧
    (Port.pulse (run (board n true) t) (site n) ↔ t=1230) := by
  refine ⟨?_,Resend.pulse (rest n true) (closed n) h⟩
  rw [Resend.arrived (rest n true) (closed n) h,(samples n (t/11) (by omega)).2.2,
    dataAt,decide_eq_false_iff_not]
  omega

theorem missed : arrival (run (board n true) 20) (site n) ∧
    run (board n true) 20 (site n+9)=true ∧
    ¬Port.pulse (run (board n true) 20) (site n) ∧
    Port.Rest (run (board n true) 22) (site n) :=
  ⟨(contacts n 20 (by decide)).1.mpr (.inl rfl),(samples n 1 (by decide)).2.1,
    fun p => absurd ((contacts n 20 (by decide)).2.mp p) (by decide),
    (samples n 2 (by decide)).1⟩

theorem openGate (j : Nat) (h : 2≤j) (l : j≤111) :
    opened (board n true) (site n) j :=
  Resend.stays (rest n true) (j:=2) (samples n 2 (by decide)).2.1 h
    (fun i u => (closed n).2 i (by omega))

theorem catchAt : Port.firstPulse (board n true) (site n) 1230 :=
  (rest n true).start (j:=111) (closed n)

theorem spatial : first (board n true) (1261+26*n) :=
  ((rest n true).delay _).mpr ⟨1230,catchAt n,rfl⟩

theorem heartbeat : Column.Heartbeat.breaks (board n true) (1260+26*n) :=
  Resend.nextLow (rest n true) (j:=2) (k:=111)
    (openGate n _ (by decide) (by decide)) (fun i h => (closed n).2 i (by omega))
    (by decide) (closed n).1.2
    (fun i h l p => (closed n).2 i l ⟨openGate n i h (by omega),p⟩)

theorem silent : ¬rings (board n false) :=
  Rounds.silent (ready n false) (top n false) (by decide +kernel)

theorem never (t : Nat) : ¬arrival (run (board n false) t) (site n) := by
  have v (j : Nat) : ¬data (board n false) (site n) j := by
    have e := Rounds.closes (ready n false) (top n false) (by decide +kernel)
    have k := (Rounds.persist e (11*j)).2
    rw [←run_add,show 9+11*j=11*j+9 by omega,show (10+11*j)%11=10 by omega] at k
    have c : ∀ i : Fin 512,(shield 10).testBit i.val=true → i.val.testBit 0=true :=
      by decide +kernel
    have s := c ⟨word (run (board n false) (11*j+9)) (gate (n+1)) 9,short ..⟩ k
    dsimp only at s
    rw [word_bit _ _ (by decide),show gate (n+1)+↑(0:Nat)=site n+10 by unfold gate site;omega] at s
    exact fun h => Bool.false_ne_true (h.symm.trans s)
  have z : ∀ i<t/11,¬Port.doubleLow (board n false) (site n) i := fun i _ p => v i p.2
  rintro ⟨p,s⟩
  have l := ((rest n false).phase z).mp p
  apply v (t/11)
  rw [Resend.data,show 11*(t/11)+9=t by omega]
  exact s

theorem exactReport :
    (Column.detects ((code n).row [b]) ↔ marked b) ∧
    (Column.Heartbeat.intact ((code n).row [b]) ↔ b=false) := by
  have r : rings (board n b) ↔ b=true := by
    cases b
    · exact iff_of_false (silent n) (by decide)
    exact iff_of_true (spatial n).rings rfl
  rw [placed,mark,Column.Heartbeat.exact_clock (ready n b),Column.equivalence (ready n b),r]
  simp

end Rule30.Coupler.FlareMark
