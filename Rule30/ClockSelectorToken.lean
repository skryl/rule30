import Rule30.ClockSelectorTape
import Rule30.Forward

/-!
Six rays convert a change in the incoming clock into the four-cell
entry register of the programmable gate stream. Until the handoff
the effective output is identical for both operands.
-/
namespace Rule30.ClockSelector
open Ruler (frame)
open HiddenTile (Strip tick)

def Alert (x : Row) (j : Int) (b : Bool) :=
  if b then Pulse x j else ∀ t<7, Quiet (frame x t) j (odd t)

def send : Nat → Nat
  | 0 => 0xbd59
  | n+1 => tick (send n)

def rising (b : Bool) (t : Nat) := if b then send t % 4 else 2+(t%2)

def effective (w : Nat) := (w.testBit 0,w.testBit 0 || w.testBit 1)

def drive (b : Bool) : Nat → Nat
  | 0 => 21
  | n+1 => tick (64 * rising b n + drive b n) % 64

def emit (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => tick (emit w n)

theorem run_strip {x : Row} {j : Int} {w : Nat}
    (h : Strip x j 16 w) (t : Nat) :
    Strip (frame x t) j (16-2*t) (emit w t) := by
  induction t with
  | zero => rw [Ruler.origin,emit]; exact h
  | succ t ih =>
    rw [emit,show 16-2*(t+1) = 16-2*t-2 by omega]
    exact ih.next

theorem drive_table (b : Bool) : ∀ t : Fin 7,
    drive b t.val < 64 ∧ cold (odd (1+t.val)) (6,drive b t.val) = true ∧
    ∀ w : Fin 4, effective w.val = effective (rising b t.val) →
      tick (64*w.val + drive b t.val) % 64 = drive b (t.val+1) := by
  cases b <;> decide +kernel

theorem incoming {x : Row} {j : Int} {b : Bool} (z : Alert x j b) (t : Nat) (ht : t<7) :
    ∃ w : Fin 4, Strip (frame x t) j 2 w.val ∧ effective w.val = effective (rising b t) := by
  cases b with
  | true =>
    refine ⟨⟨send t%4,by omega⟩,?_,rfl⟩
    have f : ∀ i : Fin 7, emit 0xbd59 i.val % 4 = send i.val % 4 ∧
        emit 0x5559 i.val % 4 = send i.val % 4 := by decide +kernel
    change Pulse x j at z
    exact z.elim (fun l => (run_strip l t).trim (by omega) (f ⟨t,ht⟩).1)
      (fun l => (run_strip l t).trim (by omega) (f ⟨t,ht⟩).2)
  | false =>
    change ∀ u<7, Quiet (frame x u) j (odd u) at z
    obtain ⟨m,q⟩ := z t ht
    let a := frame x t j
    let b := frame x t (j+1)
    have bit (a b : Bool) : ∃ w : Fin 4, w.val.testBit 0 = a ∧ w.val.testBit 1 = b := by
      cases a <;> cases b
      · exact ⟨0,by decide⟩
      · exact ⟨2,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨3,by decide⟩
    obtain ⟨w,h0,h1⟩ := bit a b
    refine ⟨w,?_,?_⟩
    · intro i hi
      rcases show i=0 ∨ i=1 by omega with rfl | rfl
      · simpa [a] using h0.symm
      · simpa [b] using h1.symm
    · have e : effective (rising false t) = (odd t,true) := by
        have hh : ∀ i : Fin 7, effective (rising false i.val) = (odd i.val,true) := by decide
        exact hh ⟨t,ht⟩
      rw [e,effective,h0,h1]
      exact Prod.ext m q

theorem outputs {x : Row} {j : Int} {b : Bool}
    (h : Strip x (j-6) 6 21) (z : Alert x j b) (t : Nat) (ht : t≤7) :
    Strip (frame x t) (j-6) 6 (drive b t) := by
  induction t with
  | zero => rw [Ruler.origin]; exact h
  | succ t ih =>
    obtain ⟨w,p,e⟩ := incoming z t (by omega)
    have f := drive_table b ⟨t,by omega⟩
    have u := HiddenTile.Pace.join (l:=6) (ih (by omega)) p f.1
    exact u.next.trim (by decide) (f.2.2 w e)

theorem token {x : Row} {j : Int} {b : Bool}
    (h : Strip x (j-6) 6 21) (z : Alert x j b) :
    (∀ t<7, Quiet (frame x t) (j-6) (odd (1+t))) ∧
      Strip (frame x 7) (j-6) 4 (Forward.state b) := by
  constructor
  · intro t ht
    exact cold_sound (z:=(6,drive b t)) (drive_table b ⟨t,ht⟩).2.1 (outputs h z t (by omega))
  exact (outputs h z 7 (by decide)).trim (by decide) (by cases b <;> decide)

end Rule30.ClockSelector
