import Rule30.TrackSpoolDuoPathDecision

/-! A fixed raw site within the action gate gives the retained
marker of an incoming-parity scan. Clearing a survivor toggles
the outgoing high bit. The edit occurs after all the mask sites. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q code Live token)
open Quad.Cut (Changed Opposite)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

def bit (d : Q) (a : Action) := a.lo && !d.lo

theorem pin (d : Q) (a : Action) :
    (cross ((code d).take 5) (gate a)).2[24]?=some (bit d a) := by
  rw [gate,Cross.join]
  dsimp only
  rw [List.getElem?_append_left (by rw [Cross.width,Quad.tokenWidth];decide)]
  rcases d with ⟨b,c⟩
  rcases a with ⟨k,f⟩
  simp only [bit]
  cases b <;> cases c <;> cases k <;> decide +kernel

theorem tokenHit (h : Bool) :
    Changed true ⟨false,h⟩ (token false) 24 (Quad.rotate ⟨false,h⟩) := by
  refine ⟨Pair.changed (Quad.rotate ⟨false,h⟩),⟨rfl,rfl⟩,?_⟩
  cases h <;> decide +kernel

theorem gateHit (d : Q) (a : Action) (h : bit d a=true) :
    Changed true d (gate a) 24 (advance a d) := by
  rcases d with ⟨l,k⟩
  rcases a with ⟨b,f⟩
  simp [bit] at h
  obtain ⟨rfl,rfl⟩ := h
  let q : Q := ⟨false,k⟩
  let u : Action := ⟨true,f⟩
  have t := tokenHit k
  change Changed true q (token false ++ Quad.adjust (!f true) (f false)) 24 (advance u q)
  apply Quad.Cut.extended t (by rw [Quad.tokenWidth];decide) (Quad.switch q false).1
  intro r e
  refine ⟨_,?_,Quad.correct ..⟩
  simp only [Opposite,↓reduceIte] at e ⊢
  simp [Quad.flip,e.1,e.2,Quad.rotate,advance,u,q]

variable {α : Type}
def offset (a : Alphabet α) (r : Nat) := 304*r*(a.B/2)+24

theorem short (a : Alphabet α) (r : Nat) : offset a r<width a r := by
  unfold offset width;omega

theorem unitHit (a : Alphabet α) (r : Nat) (u : Sym α → Action) (d : Q) (t : Sym α)
    (h : bit d (u t)=true) :
    Changed true d (unit a r u t) (offset a r) (advance (u t) d) := by
  have p := Quad.Cut.prepended (fieldHold d r (a.place t) (List.range (a.B/2)))
    (gateHit d (u t) h)
  rw [fieldWidth,List.length_range] at p
  exact p

theorem raw {a : Alphabet α} {r j : Nat} {u : Sym α → Action} {d : Q} {t : Sym α}
    {x : Row} {z : Int} (h : Live x j z d (unit a r u t)) :
    Cross.raw x (j+1) (z-↑(offset a r))=bit d (u t) := by
  have e := Quad.jump h (fieldHold d r (a.place t) (List.range (a.B/2)))
  rw [fieldWidth,List.length_range] at e
  have k := Option.some.inj ((Quad.History.stage e (i:=24)
    (by rw [gateWidth];decide)).symm.trans (pin d (u t)))
  rw [←k]
  congr 1
  unfold offset
  omega

end Rule30.TrackSpool.Duo.Twins.Path.Mark
