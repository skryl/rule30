import Rule30.TrackSpoolQuotientDelayPaceChargeRoll
import Rule30.TrackSpoolQuotientDelaySelect

/-!
Once the first write arrives, a single live cell chooses whether the
second write is immediate or waits a tick. In either case the next
tail bit is available one tick after this second write. Its complement
follows one tick later, including after a one-cell intervention.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open Order (Word binary)
open Queue (outTime)
open LampStop.Octave.Half (parity)
set_option maxHeartbeats 4000000

def pause (b : Bool) := (!b).toNat
def patch (b d e : Bool) := 8*62+slot b d e
def edit (b d e g : Bool) := HiddenTile.Cascade.change (patch b d e) 2 (!g)

theorem logic : ∀b d e g : Bool,
    let z := edit b d e g
    let s := pause g
    (patch b d e).testBit 2=(!d) ∧
    (Select.advance z s).testBit 2=false ∧
    (Select.advance z s).testBit 3=(!g) ∧
    (Select.advance z s).testBit 4=g ∧
    (Select.advance z (s+1)).testBit 0=e ∧
    (Select.advance z (s+2)).testBit 0=(!e) := by
  decide +kernel

def Gate (x : Row) (j : Int) (g e : Bool) :=
  let s := pause g
  x (j-1)=(!g) ∧ (∀r,r<s → frame x r (j-1)=true) ∧
  frame x s (j-1)=false ∧ frame x s j=(!g) ∧ frame x s (j+1)=g ∧
  frame x (s+1) (j-3)=e ∧ frame x (s+2) (j-3)=(!e)

variable {x : Row} {j : Int} {b d e : Bool}

theorem contact (x : Row) (j : Int) (b d : Bool) (w : Word) :
    Strip (frame (load x j b (d::w)) (outTime b (d::w))) (port j-3)
      11 (patch b d (parity (binary w))) := by
  have r := receive x j b d w
  dsimp only at r
  have t := (Queue.contact (reserve x j (d::w).length) j b (d::w)).2.2.2.1
  have c := (visit b d (parity (binary w))).2.1
  rw [show port j-3=port j-↑(3:Nat) by omega] at r ⊢
  exact HiddenTile.Pace.join (l:=3) r t c

theorem write (h : Strip x (j-3) 11 (patch b d e)) (g : Bool) :
    Gate (put x (j-1) (!g)) j g e := by
  obtain ⟨_,a,c,f,y,z⟩ := logic b d e g
  have p := HiddenTile.Cascade.edit h 2 (!g)
  rw [show j-3+↑(2:Nat)=j-1 by omega] at p
  let u := put x (j-1) (!g)
  change Strip u (j-3) 11 (edit b d e g) at p
  have l : pause g≤1 := by cases g <;> decide
  have v := Select.steps p (pause g)
  refine ⟨by rw [put,if_pos rfl],?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    have t : g=false := by cases g <;> simp [pause] at hr ⊢
    rw [show r=0 by omega,Ruler.origin,put,if_pos rfl,t];rfl
  · have i := (v 2 (by omega)).trans a
    rwa [show j-3+↑(2:Nat)=j-1 by omega] at i
  · have i := (v 3 (by omega)).trans c
    rwa [show j-3+↑(3:Nat)=j by omega] at i
  · rw [show j+1=j-3+↑(4:Nat) by omega]
    exact (v 4 (by omega)).trans f
  · simpa using ((Select.steps p (pause g+1)) 0 (by omega)).trans y
  simpa using ((Select.steps p (pause g+2)) 0 (by omega)).trans z

theorem normal (h : Strip x (j-3) 11 (patch b d e)) : Gate x j d e := by
  have l := (h 2 (by decide)).trans (logic b d e d).1
  rw [show j-3+↑(2:Nat)=j-1 by omega] at l
  have eq : put x (j-1) (!d)=x := by
    funext k
    rw [put]
    split
    · subst k;exact l.symm
    rfl
  have g := write h d
  rwa [eq] at g

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
