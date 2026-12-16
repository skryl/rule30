import Rule30.CouplerGateWalk

/-! A fixed five-position test on the stream of physical
clearance bits. Only the old moving Queue clock remains. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
variable {P u : Word} {w : List α} {s : Nat → Bool}
open Queue (board panel Panel Event ticks data)
open Queue.Flare.Focus.Path (state)
open Weave.QueueRun (seed)

theorem agree {i : Nat} (q : ∀j,j<i+12+Beacon.offset a+1 → s j=rawHeads P u j) :
    window (Beacon.offset a) s i=window (Beacon.offset a) (rawHeads P u) i := by
  have h : 1≤Beacon.offset a := by unfold Beacon.offset;omega
  rw [window,window,q (i+2) (by omega),q (i+3) (by omega),q (i+12) (by omega),
    q (i+13) (by omega),q _ (by omega)]

theorem observer (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w) :
    test (width (a.program c)) (Beacon.offset a) (seed (machine (a.program c)) u) ↔
      Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨i,t,x,h,e⟩
    rw [agree a (i:=8*i) (follows h).2] at e
    exact (correct a c ne r f (s:=rawHeads (a.program c) u) (fun _ _ => rfl)).mp ⟨i,e⟩
  intro d
  obtain ⟨i,h,v⟩ := armed a c ne r f d
  obtain ⟨x,g⟩ := built h.1
  exact ⟨i,_,x,g,v _ (fun _ _ => rfl)⟩

open Weave.Counter (Program)
variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem two :
    test (width (Track.Binary.payload p)) (Beacon.offset (Weave.Counter.Small.symbols m))
      (Track.Binary.row p z) ↔ Halts (Two.step p) (Two.stopped p) z := by
  obtain ⟨f,d⟩ := Weave.Counter.Small.correct p z
  exact (observer _ _ (Weave.Counter.Small.nonempty p)
    ((Weave.Counter.Small.symbols m).represents _ (Weave.Counter.Small.present z)) f).trans d

def common := test (width Track.Twin.Fixed.P) 16777241

theorem fixed : common (Track.Twin.Fixed.row p z) ↔ Halts (Two.step p) (Two.stopped p) z := by
  obtain ⟨f,d⟩ := Track.Twin.compact_correct Universal.program (Universal.initial p z)
  rw [common,←Beacon.width.2]
  exact (observer _ _ (Track.Twin.nonempty Universal.program)
    (Beacon.board.represents _ (Track.Twin.present (Universal.initial p z))) f).trans
    (d.trans (Universal.fixed p z))

theorem witness (d : Halts (Two.step p) (Two.stopped p) z) :
    ∃ i y, let j := 8*i+12+16777241
           let h := rawHeads Track.Twin.Fixed.P (Beacon.raw p z)
           Trace (width Track.Twin.Fixed.P) (Track.Twin.Fixed.row p z) h (j+1) y ∧
           window 16777241 h (8*i)=true ∧ Beacon.Fires Track.Twin.Fixed.P (Beacon.raw p z) j false ∧
           ∀n,Beacon.watch Track.Twin.Fixed.P (Beacon.raw p z) j n (Track.Twin.Fixed.row p z)=true := by
  obtain ⟨f,t⟩ := Track.Twin.compact_correct Universal.program (Universal.initial p z)
  obtain ⟨i,l,v⟩ := armed _ _ (Track.Twin.nonempty Universal.program)
    (Beacon.board.represents _ (Track.Twin.present (Universal.initial p z))) f
    (t.mpr ((Universal.fixed p z).mpr d))
  obtain ⟨y,q⟩ := built l.1
  rw [←Beacon.width.2]
  exact ⟨i,y,q,v _ (fun _ _ => rfl),l,Beacon.reading l⟩

end Rule30.Coupler.Gate
