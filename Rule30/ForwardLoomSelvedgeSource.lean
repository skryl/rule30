import Rule30.ForwardLoomSelvedgeTag

/-! All the raw command contacts and the value of the stored
generated bit are preserved on the common background. -/
namespace Rule30.ForwardLoom.Selvedge.Tag
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (entry choice stride span pads code source seed heads final track)
open HiddenTile.Holly.Home.Nine.Seven (raw sample Tap)

def point (k : Nat) := 24574+stride*k

variable {m d k : Nat} {b : Bool}

theorem register (d : Nat) (b : Bool) (h : k≤m) (i : Bobbin.Mode) :
    shows (run (data d m b) (point k)) (code i) ↔ i=track d (choice b) k := by
  have a := (starts d m b).stored (2+7*k) (by unfold amount;omega) (code i)
  rwa [orbit,show period*(2+7*k)=point k by unfold period point stride;omega,
    Bobbin.runAfter,Bobbin.computed,Bobbin.unique] at a

theorem capture (d : Nat) (b : Bool) (h : k<m) (p : Tap) (q : Bobbin.Bounds p) :
    raw (run (data d m b) (point k)) p=sample (code (track d (choice b) k)) p := by
  obtain ⟨_,g⟩ := (starts d m b).turn (2+7*k) (by unfold amount;omega)
  rw [orbit,show period*(2+7*k)=point k by unfold period point stride;omega,
    Bobbin.runAfter,Bobbin.computed,Bobbin.complete,Bobbin.probe] at g
  exact Bobbin.capture g p q

theorem head (d : Nat) (b : Bool) (h : k<m) (r : Fin 5) :
    raw (run (data d m b) (point k)) (Bobbin.readAt (final d k) r)=
      Bobbin.tip (line source (seed d (choice b)) (5*k+r.val)) := by
  rw [capture _ _ h _ (Bobbin.bounds _ _).1,(Bobbin.inputs _ _ _).1,Bobbin.reading]
  rfl

theorem append (d : Nat) (b : Bool) (h : k<m) (r s : Fin 5) :
    let x := run (data d m b) (point k)
    let u := raw x (Bobbin.strobeAt (final d k) r)
    u=Bobbin.tip (line source (seed d (choice b)) (5*k+r.val)) ∧
    raw x (Bobbin.writeAt (final d k) r s)=(Bobbin.payload u r)[s.val]?.getD false := by
  dsimp only
  rw [capture _ _ h _ (Bobbin.bounds _ _).2.1,(Bobbin.inputs _ _ _).2,
    Bobbin.reading,capture _ _ h _ ((Bobbin.bounds _ _).2.2 s),Bobbin.outputs]
  exact ⟨rfl,rfl⟩

theorem stored (d : Nat) (b : Bool) (l : Nat) (a : l≤pads d) (h : span d+l≤m) :
    run (data d m b) (point (span d+l)) 7=(!b) := by
  have q := (register d b h (track d (choice b) (span d+l))).mpr rfl
  rw [Bobbin.lap,Bobbin.early (by cases b <;> decide) (by unfold span;omega)] at q
  cases b <;> exact q 7 (by decide)

end Rule30.ForwardLoom.Selvedge.Tag

namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass (stock bit)

theorem Ready.clock {x : Row} {f : Feed} {i : Phase} {n : Nat}
    (g : Ready x f i n) (t : Nat) (j : Int) (u : j≤sensor) :
    run x (endTime n+t) j=bit (111+j+10*↑(endTime n+t:Nat)) := by
  have h := g.end.stock t j u
  rw [orbit,←run_add,←Nat.add_assoc,stock] at h
  rw [endTime,h]
  have a := (padding n).2.2
  apply bit.same
  unfold shift period duration
  omega

end Rule30.ForwardLoom.Selvedge
