import Rule30.CompassBellApertureSevenSoundPortRivetPinInstall

/-! Two preparations with equal suffixes have exactly the same
observable outcome. This lets us test an actual one-cell change
while keeping every preceding row literally unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin
open Meter.Thirteen (FirstAt)

structure Ring (y : Nat → Row) (t n : Nat) : Prop where
  before : ∀i<first t n,Reef.Rhythm (y i) i
  warning : Reef.warn (y (13*laps t n))=true
  marker : Reef.gate (y (first t n))=true
  missed : y (first t n) 0=false
  horizontal : FirstAt (fun i=>Sound.alarmBit.fires (y i)) (first t n)
  vertical : FirstAt (Meter.Thirteen.alarm y) (first t n+19)
  empty : Meter.Thirteen.tape (y (first t n+19))=[]

def Rest (y : Nat → Row) := ∀i,Reef.Rhythm (y i) i ∧ ¬Meter.Thirteen.alarm y i
def Verdict (y : Nat → Row) (t n : Nat) (r : Bool) := if r then Ring y t n else Rest y

structure Follows (y : Nat → Row) (x : Row) (t n : Nat) : Prop where
  ready : Prepared x t n
  before : ∀i<t,Lower (y i) 0 (8+i)
  agree : ∀i≥t,y i=run x i

variable {y : Nat → Row} {x : Row} {t n i : Nat} {r : Bool}

theorem Prepared.west (h : Prepared x t n) (l : i≤epoch t) : Lower (run x i) 0 (8+i) := by
  have a := h.field
  rw [show epoch t=i+(epoch t-i) by omega,run_add] at a
  have q := Fork.westward (Latch.west a) (i+13*(n+1))
  rw [show base t n-41*↑(epoch t-i:Nat)-41*↑(i+13*(n+1):Nat)=0 by
    unfold base hops;omega] at q
  exact q.phase (by omega)

theorem Prepared.follows (h : Prepared x t n) : Follows (run x) x t n :=
  ⟨h,fun _ l=>h.west (by unfold epoch;omega),fun _ _=>rfl⟩

theorem Follows.vertical (h : Follows y x t n) (i : Nat) :
    Meter.Thirteen.alarm y i ↔ Meter.Thirteen.alarm (run x) i := by
  have e (j : Nat) : y j (-11)=run x j (-11) := by
    by_cases a : j<t
    · exact (h.before _ a 11).trans ((h.ready.west (i:=j) (by unfold epoch;omega)) 11).symm
    rw [h.agree _ (by omega)]
  simp only [Meter.Thirteen.alarm,e]

theorem Follows.rhythm (h : Follows y x t n) (a : Reef.Rhythm (run x i) i) :
    Reef.Rhythm (y i) i := by
  by_cases e : i<t
  · exact Reef.shape (h.before _ e)
  rwa [h.agree _ (by omega)]

theorem Follows.ring (h : Follows y x t n) (v : run x t (site t n)=true) : Ring y t n := by
  have a := h.ready.on v
  have e := h.ready.fresh.toReady.vertical a
  have g : t≤13*laps t n := by unfold laps epoch;omega
  have k : t≤first t n := by unfold first;omega
  exact ⟨fun i l=>h.rhythm (a.before _ l),by rw [h.agree _ g];exact a.request,
    by rw [h.agree _ k];exact a.marker,by rw [h.agree _ k];exact a.low,
    ⟨by dsimp only;rw [h.agree _ k];exact a.fires,
      fun i l=>(h.rhythm (a.before _ l)).silent⟩,
    ⟨(h.vertical _).mpr e.1.1,fun i l z=>e.1.2 i l ((h.vertical i).mp z)⟩,
    by rw [h.agree _ (by omega)];exact e.2⟩

theorem Follows.rest (h : Follows y x t n) (v : run x t (site t n)=false) : Rest y := by
  obtain ⟨q,s⟩ := h.ready.off v
  exact fun i=>⟨h.rhythm (s.1 i).1,fun e=>h.ready.fresh.toReady.quiet q i ((h.vertical i).mp e)⟩

theorem Follows.result (h : Follows y x t n) : Verdict y t n (run x t (site t n)) := by
  cases e : run x t (site t n)
  · exact h.rest e
  exact h.ring e

theorem Verdict.exact (h : Verdict y t n r) :
    ((∃i,Sound.alarmBit.fires (y i)) ↔ r=true) ∧ ((∃i,Meter.Thirteen.alarm y i) ↔ r=true) := by
  cases r with
  | true =>
    change Ring y t n at h
    exact ⟨iff_of_true ⟨_,h.horizontal.1⟩ rfl,iff_of_true ⟨_,h.vertical.1⟩ rfl⟩
  | false =>
    change Rest y at h
    exact ⟨iff_of_false (fun ⟨_,a⟩=>(h _).1.silent a) Bool.false_ne_true,
      iff_of_false (fun ⟨_,a⟩=>(h _).2 a) Bool.false_ne_true⟩

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
