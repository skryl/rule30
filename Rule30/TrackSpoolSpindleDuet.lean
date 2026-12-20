import Rule30.TrackSpoolSpindleReelAfter

/-!
A compact junction for two adjacent eight-cell X letters. Both
letters contribute to a generated X(NAND) which can immediately
drive the ordinary Spindle, Burst or Reel operations. As in the
single-letter gates, the entire downstream stock is preserved.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile (Strip)
open StripPlan (Part)
open Ruler (frame)
set_option maxHeartbeats 8500000
set_option Elab.async false

def pair (a b : Bool) := 2^8*letter b+letter a
def Two (x : Row) (j : Int) (a b : Bool) := Strip x j 16 (pair a b)
def nand (a b : Bool) := !(a && b)
def mid (a b : Bool) := if a then if b then 0x360 else 0x660 else 0x920

def p : Part := ⟨12,9,0x55f,by decide,by decide⟩
def q : Part := ⟨8,6,0x66,by decide,by decide⟩
def gate := [p,q]

theorem check : ∀a b : Bool,
    pair a b<2^16 ∧ mid a b<2^12 ∧
    (∀i : Fin 6,(pair a b).testBit i.val=false) ∧
    (∀i : Fin 4,(mid a b).testBit i.val=false) ∧
    (∀u : Fin 4,
      (Quotient.Delay.Select.advance (2^12*(2^16*u.val+pair a b)+p.code) 9)%4096=mid a b) ∧
    (Quotient.Delay.Select.advance (2^8*mid a b+q.code) 6)%256=letter (nand a b) := by
  decide +kernel

variable {x : Row} {j : Int} {a b : Bool} {ps : List Part}

theorem together (u : X x j a) (v : X x (j+8) b) : Two x j a b := by
  have h : Strip x (j+8-↑(8:Nat)) 8 (letter a) := by
    rw [show j+8-↑(8:Nat)=j by omega];exact u
  have g := HiddenTile.Pace.join h v (by cases a <;> decide)
  rw [show j+8-↑(8:Nat)=j by omega] at g
  exact g

theorem Two.left (h : Two x j a b) : X x j a := by
  exact HiddenTile.Strip.trim h (by decide) ((by decide : ∀a b,pair a b%256=letter a) a b)

theorem Two.right (h : Two x j a b) : X x (j+8) b := by
  intro i l
  rw [show j+8+↑i=j+↑(8+i:Nat) by omega,h _ (by omega)]
  exact (by decide : ∀a b,∀i : Fin 8,(pair a b).testBit (8+i.val)=(letter b).testBit i.val)
    a b ⟨i,l⟩

theorem Two.first (h : Two x j a b) (s : StripPlan.Ready x j (p::ps)) :
    Strip (frame x 9) (j-12) 12 (mid a b) ∧
    StripPlan.Ready (frame x 9) (j-12) ps := by
  have g := check a b
  obtain ⟨u,v⟩ := Burst.room h g.1 2
  have z := HiddenTile.Pace.join s.first v p.bound
  refine ⟨(Quotient.Delay.Select.steps z 9).trim (Nat.le_refl _) (g.2.2.2.2.1 u),?_⟩
  apply s.again
  intro i l
  change i+12<2*9 at l
  rw [h _ (by omega)]
  exact g.2.2.1 ⟨_,by omega⟩

theorem second (h : Strip x j 12 (mid a b)) (s : StripPlan.Ready x j (q::ps)) :
    X (frame x 6) (j-8) (nand a b) ∧ StripPlan.Ready (frame x 6) (j-8) ps := by
  have g := check a b
  have z := HiddenTile.Pace.join s.first h q.bound
  refine ⟨(Quotient.Delay.Select.steps z 6).trim (Nat.le_refl _) g.2.2.2.2.2,?_⟩
  apply s.again
  intro i l
  change i+8<2*6 at l
  rw [h _ (by omega)]
  exact g.2.2.2.1 ⟨_,by omega⟩

theorem Two.merge (h : Two x j a b) (s : StripPlan.Ready x j (gate++ps)) :
    X (frame x 15) (j-20) (nand a b) ∧ StripPlan.Ready (frame x 15) (j-20) ps := by
  obtain ⟨m,t⟩ := h.first s
  have f := second m t
  rw [←Ruler.add,show j-12-8=j-20 by omega] at f
  exact f

end Rule30.TrackSpool.Spindle.Duet
