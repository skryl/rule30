import Rule30.HiddenTileIvyWires

/-! Two literal installations can be compared on the full
column at any absolute tick. A single physical veto need not
use the same packet sequence as the other history. -/
namespace Rule30.HiddenTile.Ivy.Literal
open Willow (Slot)
open Twig (state Feed Strike)

variable {x y : Row} {f : Feed} {i a : Slot} {r s : Nat → Row} {b c : Nat → Slot}
  {k d j : Nat}

theorem compare (g : Schedule r f 0 b) (h : Schedule s f 0 c) (t : Nat) :
    r t probe≠s t probe ↔ differs (b (t/period)) (c (t/period)) (t%period) := by
  obtain ⟨v,p,u⟩ := g (t/period)
  obtain ⟨w,q,z⟩ := h (t/period)
  have a := Nat.mod_lt t (show 0<period by decide)
  have e := u _ a
  have l := z _ a
  rw [Nat.div_add_mod] at e l
  rw [e,l]
  exact p.diff q a

theorem Mounted.compare (g : Mounted x f i) (h : Mounted y f a) (t : Nat) :
    run x t 0≠run y t 0 ↔
      differs (state f 0 i (t/period)) (state f 0 a (t/period)) (t%period) := by
  rw [←trace,←trace]
  exact Literal.compare (Starts.scheduled g) (Starts.scheduled h) t

theorem Mounted.compareEdit (g : Mounted x f i) (h : Mounted y f a) (z : occupied x k)
    (v : Strike d j) (t : Nat) :
    veto x k d j t 0≠run y t 0 ↔
      differs (updated f 0 i k (t/period)) (state f 0 a (t/period)) (t%period) := by
  rw [←editedTrace,←trace]
  exact Literal.compare (Starts.filtered g (k:=k) z v) (Starts.scheduled h) t

theorem Mounted.compareInput (g : Mounted x f i) (h : Mounted y f a) (l : u<232)
    (e : Willow.older (state f 0 i k)=Willow.older (state f 0 a k)) :
    aperture x k (↑(u:Nat))=aperture y k u := by
  have z := (g.raw k).1 u l
  rw [e] at z
  simpa only [Int.zero_add] using z.trans ((h.raw k).1 u l).symm

theorem Mounted.empty (g : Mounted x f i) (t : Nat) :
    emptyAt (run x) 0 t ↔ ∃k,t=anchor k+65 ∧ state f 0 i k=0 := by
  obtain ⟨y,e⟩ : ∃y,Ready y f i := by
    let z := Twig.fill (supply f 0) i
    refine ⟨Fir.view z (-16856),?_⟩
    have q : machine (Fir.view z (-16856))=z := by
      funext j
      rw [machine,Fir.view,Fir.view]
      congr 1;omega
    rw [Ready,q]
    exact Ivy.initial _ _ _
  have b := e.empty t
  simp only [emptyAt,g.same e] at b ⊢
  exact b

end Rule30.HiddenTile.Ivy.Literal
