import Rule30.HiddenTileIvyRimReserve

/-! Two local rule evaluations at the same clock site. The first
has both lower cells zero and copies the right neighbor. During
the three later reserve contacts both choices give the same one. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older)
open Twig (Feed state input)
open Fifo (feed line Fits Unary Word)

def edgeAt (k : Nat) := period*k+24459
def Open (r : Nat → Row) (k : Nat) (b : Bool) :=
  r (edgeAt k) (-1)=false ∧ r (edgeAt k) 0=false ∧ r (edgeAt k) 1=b ∧ r (mark k) 0=b
def Safe (r : Nat → Row) (k : Nat) (b : Bool) :=
  ∀u,u<3 → r (tap k+2*u) (-1)=false ∧ r (tap k+2*u) 0=true ∧
    r (tap k+2*u) 1=b ∧ r (tap k+2*u+1) 0=true

variable {x : Row} {i : Slot} {k t : Nat} {b : Bool} {f : Feed} {w : Word} {p : CTS.Program}

private theorem left (g : Corridor x 16999 i) (a : t<77) :
    run x t (-5)=(Packet.evolve (packed i) t).testBit (395-t) := by
  obtain ⟨_,w,h,e⟩ := g
  have z := Ruler.same e t (-5-↑t) (by unfold rail;omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at z
  rw [z,h.raw.after (m:=396-t) t (by omega) _ (by omega)]
  congr 1;omega

private theorem openCheck : ∀i : Slot,
    (Packet.evolve (packed i) 7).testBit (395-7)=false ∧
    earlyBit i 7 0=false ∧ earlyBit i 7 1=(!older i) := by decide +kernel

private theorem safeCheck : ∀b : Bool, ∀k : Fin 3,
    (Packet.evolve (packed (on b)) (68+2*k.val)).testBit (395-(68+2*k.val))=false := by
  decide +kernel

theorem Ready.open (g : Ready x f i) (k : Nat) : Open (run x) k (!older (state f 0 i k)) := by
  have z := (launch (g.stage k)).free
  rw [Open,edgeAt,g.branch,snapshot,snapshot,snapshot,show 24459=gate+7 by decide,
    exit,exit,exit]
  have a := openCheck (state f 0 i k)
  exact ⟨(left z (by decide : 7<77)).trans a.1,
    (read z (by decide : 7<77) (by decide : 0≤1)).trans a.2.1,
    (read z (by decide : 7<77) (by decide : 1≤1)).trans a.2.2,rfl⟩

theorem Ready.safe (g : Ready x f i) (q : state f 0 i k=on b) :
    Safe (run x) k b := by
  intro u l
  have a := g.touch q l
  have z := (launch (g.stage k)).free
  rw [q] at z
  have d : run x (tap k+2*u) (-1)=false := by
    rw [tap,Nat.add_assoc,snapshot,show 24520+2*u=gate+(68+2*u) by unfold gate;omega,exit]
    exact (left z (by omega : 68+2*u<77)).trans (safeCheck b ⟨u,l⟩)
  refine ⟨d,a.1,a.2,?_⟩
  rw [run_add]
  change localRule (run x (tap k+2*u) (-1)) (run x (tap k+2*u) 0) (run x (tap k+2*u) 1)=true
  rw [d,a.1,a.2]
  cases b <;> rfl

theorem Loaded.gate (g : Loaded x p w) (a : Unary p w) (k : Nat) :
    Open (run x) k (decide (line p w k=[])) := by
  have e := Ready.open g k
  rw [Fifo.stateAt a.fits] at e
  rcases a k with h|h|h <;> rw [h] at e ⊢ <;> exact e

theorem Loaded.safe (g : Loaded x p w) (a : Fits p w)
    (h : line p w k=if b then [true,true] else [true]) :
    Safe (run x) k b := by
  apply Ready.safe g
  rw [Fifo.stateAt a,h]
  cases b <;> rfl

end Rule30.HiddenTile.Ivy.Rim
