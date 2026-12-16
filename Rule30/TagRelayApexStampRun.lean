import Rule30.TagRelayApexStampCone
import Rule30.TagRelayApexBeaconLongRun

/-! A literal detector with zero reporting delay. The known western extent at each visit suffices to cover the long single-site certificate. No row preceding or following the tested row enters the detector. -/
namespace Rule30.TagRelay.Apex.Stamp
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Beacon Beacon.Long
set_option Elab.async false

/-- Sufficient known launch length whenever the input state is five. -/
def Marked (m : Nat) (c : Command) :=
  ∀{x y : Row}, Ready x (c.tape y) 5 → (marker (aperture m)).fires x

variable {x y : Row} {r : Receiver} {n t k m : Nat} {i : Nibble}
  {p : Stream.Program} {cs : List Command}

theorem marks (g : Ready x (route r n y) 5)
    (l : 2109+Long.length m≤2162+9*n) : (marker (aperture m)).fires x :=
  present g (by unfold aperture;omega)

theorem last (g : Ready x (Selvedge.finish k) 5)
    (u : 2109+Long.length m≤13790+63*k) : (marker (aperture m)).fires x :=
  marks (r:=reader) (n:=1292+7*k) (y:=supply (carry k Fixed.lower)) g (by omega)

theorem stream (g : Ready x (Stream.tape p 0) i)
    (a : ∀n,Long.Fits m (p n)) (b : ∀n,Marked m (p n)) (t : Nat) :
    (marker (aperture m)).fires (run x t) ↔
    ∃n,t=Stream.clock p n ∧ Stream.state p i n=5 := by
  constructor
  · intro h
    obtain ⟨n,e,u⟩ := (Long.stream g a true _).mp (dense h)
    exact ⟨n,by omega,u⟩
  rintro ⟨n,rfl,e⟩
  have q := Stream.resume g n
  rw [e] at q
  exact b n (y:=Stream.tape p (n+1)) ⟨q.base.trans (Stream.installed p n),q.word⟩

theorem finite (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (u : 2109+Long.length m≤13790+63*k) (l : 2918+23*k≤395*m)
    (a : ∀c,c∈cs → Long.Fits m c) (b : ∀c,c∈cs → Marked m c) (t : Nat) :
    (marker (aperture m)).fires (run x t) ↔ Beacon.Seen cs i (t+2109) := by
  constructor
  · exact fun h => (Long.finite g u l a true _).mp (dense h)
  rintro ⟨q,v,rfl,e,s⟩
  rw [Sequence.lay_append] at g
  have h := Sequence.send (cs:=q) g
  rw [s] at h
  rw [show t=Sequence.size q by omega]
  cases v with
  | nil =>
    rw [Sequence.lay] at h
    exact last h u
  | cons c cs =>
    rw [Sequence.lay] at h
    exact b c (by simp) h

end Rule30.TagRelay.Apex.Stamp
