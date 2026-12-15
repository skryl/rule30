import Rule30.CyclicBankRewrite

/-! Three adjacent sites simultaneously hold the generated pair
and occupancy. The same pair is read later at a fixed position.
Five further sites supply a validity signal on every tick. All
five are east of the payload, preserving the clock for a payload
intervention at a reached record. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

def emit (r : Record) : List Bool := if r.present then [r.high,r.high] else []

def occupied (x : Row) (j : Int) := if x (j+2) then [x j,x (j+1)] else []
def clock (x : Row) := !x 267 && x 271 && !x 279 && !x 296 && !x 297
def receive (x : Row) := if clock x then occupied x 244 else []

def Slot (x : Row) (j : Int) (r : Record) :=
  x j=(r.present && r.high) ∧ x (j+1)=(r.present && r.high) ∧ x (j+2)=r.present

theorem Slot.word {x : Row} {j : Int} {r : Record} (a : Slot x j r) :
    occupied x j=emit r := by
  rw [occupied,a.1,a.2.1,a.2.2,emit]
  cases r.present <;> rfl

private theorem code (r : Record) :
    view 9 235 r=(r.present && r.high) ∧ view 9 236 r=(r.present && r.high) ∧
    view 9 237 r=r.present := by cases r;decide +revert +kernel

theorem stored (s : Bank) (i : Int) (n : Nat) :
    Slot (run (row s) (17*n+9)) (244-272*i+17*(n:Int)) (s i) := by
  obtain ⟨a,b,c⟩ := code (s i)
  refine ⟨Eq.trans ?_ ((read s n i 9 235 (by decide)).trans a),
    Eq.trans ?_ ((read s n i 9 236 (by decide)).trans b),
    Eq.trans ?_ ((read s n i 9 237 (by decide)).trans c)⟩
  all_goals congr 1;omega

theorem stored.port (s : Bank) (i : Nat) :
    Slot (run (row s) (272*i+9)) 244 (s i) := by
  have e := stored s i (16*i)
  rw [show 17*(16*i)+9=272*i+9 by omega,
    show 244-272*(i:Int)+17*↑(16*i : Nat)=244 by omega] at e
  exact e

private def mark (f : Samples) := !f 0 267 && f 0 271 && !f 0 279 && !f 0 296 && !f 0 297

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem validity (q : Fin 272) (a : Record) :
    mark (picture q.val a)=decide (q.val=9) := by
  cases a;decide +revert +kernel

theorem clock.exact (s : Bank) (t : Nat) : clock (run (row s) t)=decide (t%272=9) := by
  let n := t/272
  let q := t%272
  have l : q<272 := Nat.mod_lt _ (by decide)
  have f := validity ⟨q,l⟩ (s (index n q))
  have r (j : Nat) (a : 186≤j) (b : j≤297) := picture.valid s n q 0 j l (by decide) a b a
  dsimp only [mark] at f
  rw [←r 267 (by decide) (by decide),←r 271 (by decide) (by decide),
    ←r 279 (by decide) (by decide),←r 296 (by decide) (by decide),
    ←r 297 (by decide) (by decide),show 272*n+q=t from Nat.div_add_mod t 272] at f
  exact f

theorem receive.exact (s : Bank) (t : Nat) :
    receive (run (row s) t)=if t%272=9 then emit (s ↑(t/272)) else [] := by
  simp only [receive,clock.exact,decide_eq_true_eq]
  split
  next e =>
    have f := stored.port s (t/272)
    rw [show 272*(t/272)+9=t by omega] at f
    exact f.word
  rfl

theorem receive.port (s : Bank) (i : Nat) :
    receive (run (row s) (272*i+9))=occupied (run (row s) 9) (244-272*(i:Int)) := by
  have e := (stored s i 0).word
  simp at e
  rw [receive.exact,if_pos (by omega),show (272*i+9)/272=i by omega,e]

end Rule30.CyclicBank
