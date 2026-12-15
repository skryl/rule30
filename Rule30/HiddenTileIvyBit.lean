import Rule30.HiddenTileIvyPanel

/-! Two inputs with a single differing cell. Their common
launch history can be as long as desired, with a growing unary
queue. A lost pair on the rise merges all remaining raw jobs. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Literal (Mounted slots Pins)
open Twig (Strike state)
open Fifo (offset line)
open Willow (Slot)

variable {n : Nat} {x y : Row}

def Test (n : Nat) (x y : Row) : Prop :=
  (∀j,x j≠y j ↔ j=16857) ∧
  Mounted x (maps (program n)) 3 ∧ Mounted y (maps (program n)) 2 ∧
  (∀k,k<2*n+1 → occupied x k ∧ occupied y k ∧
    ∀u : Nat,u<232 → aperture x k u=aperture y k u) ∧
  (∀t,run x t 0≠run y t 0 ↔ period*(2*n+1)≤t ∧ offset (t%period)) ∧
  Cyclic (run x) 0 (period*(2*n+2)) ∧ (∀t,¬emptyAt (run x) 0 t) ∧
  (∀t,emptyAt (run y) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q) ∧
  ∀k,k<n → ∀d j,Strike d j →
    (∀t,veto x k d j t 0≠run y t 0 ↔ t=period*k+24483 ∨ t=period*k+24517) ∧
    (∀t,emptyAt (veto x k d j) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q) ∧
    (∀u,slots (veto x k d j) (k+1+u)=slots (run y) (k+1+u)) ∧
    ∀u m : Nat,m<232 →
      Literal.panel (veto x k d j) (k+1+u) m=Literal.panel (run y) (k+1+u) m

theorem Test.source (a : Test n x y) (k : Nat) :
    tape (height n k) (slots (run x) k)=line (program n) [true,true,true] k ∧
    tape (height n k) (slots (run y) k)=line (program n) [true] k := by
  rw [a.2.1.packet,a.2.2.1.packet]
  exact ⟨((profile n).source (i:=3) (Or.inr (Or.inl rfl)) k).2,
    ((profile n).source (i:=2) (Or.inr (Or.inr ⟨rfl,by decide⟩)) k).2⟩

theorem Test.shortClock (a : Test n x y) :
    Fifo.First (run y) (2*n+2) 24483 := by
  obtain ⟨e,g⟩ := installation (program n)
  have h : Loaded (e.row [true]) (program n) 2 := g _
  have z := (Peak.shortClock h).1
  simp only [Fifo.First,Fifo.loss,a.2.2.1.same h] at z ⊢
  exact z

theorem literal (n : Nat) : ∃e : Encoding,Pins e ∧ Test n (e.row [true,true,true]) (e.row [true]) := by
  obtain ⟨e,b,g⟩ := Literal.installation (repeats (program n))
  have u : Mounted (e.row [true,true,true]) (maps (program n)) 3 := g _
  have v : Mounted (e.row [true]) (maps (program n)) 2 := g _
  refine ⟨e,b,?_,u,v,fun _ => sameAperture u v,delayed u v,(literalClock u).1,
    (literalClock u).2,literalReport v,fun _ a _ _ z => ⟨waveform u v a z,literalLoss u a z,
      merge u v a z,mergedRaw u v a z⟩⟩
  intro j
  rw [b]
  simp

end Rule30.HiddenTile.Ivy.Count.Peak
