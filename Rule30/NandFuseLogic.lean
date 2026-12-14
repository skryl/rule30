import Rule30.NandFuse

/-!
The two nonlinear updates use exactly the same three rays.
Any of the three physical bits can be independently replaced on
either input row. The first triple also determines the enable bit
of the second gate. The control bits survive the first gate.
-/
namespace Rule30.NandFuse
open Packet Plan.Packed Pulse
open Forward (put)
open Forward.Cert (edit edited)

structure Three where
  p : Bool
  q : Bool
  r : Bool
  deriving DecidableEq

def view (s : Row) (a : Int) : Three := ⟨s a,s (a+3),s (a+4)⟩

def plant (s : Row) (a : Int) (v : Three) : Row :=
  put (put (put s a v.p) (a+3) v.q) (a+4) v.r

def first (x y z : Bool) : Three := ⟨z ^^ x,x,y⟩
def update (v : Three) : Three := ⟨v.p ^^ (v.q || v.r),v.q,v.r⟩
def enable (x y : Bool) (v : Three) :=
  if x = y then v.q || !v.r else if x then v.r else !(v.q && v.r)
def second (e : Bool) (v : Three) := v.p ^^ (e && (v.q || v.r))

def mode (s : Row) (a : Int) := s (a+1) == s (a+2)

theorem written (s : Row) (a : Int) (v : Three) :
    view (plant s a v) a = v := by
  simp [view,plant,put,show a≠a+4 by omega,show a≠a+3 by omega,show a+3≠a+4 by omega]

theorem same (s : Row) (a : Int) : plant s a (view s a) = s := by
  funext i
  simp only [plant,view,put]
  split
  · rename_i eq;rw [eq]
  split
  · rename_i eq;rw [eq]
  split
  · rename_i eq;rw [eq]
  rfl

theorem untouched (s : Row) (a : Int) (v : Three) (j : Int)
    (ne : j ≠ a) (ne3 : j ≠ a+3) (ne4 : j ≠ a+4) :
    plant s a v j = s j := by simp [plant,put,ne,ne3,ne4]

theorem two_ticks (s : Row) (a : Int) : cell s 2 a = second (mode s a) (view s a) := by
  rw [show (2:Nat)=0+1+1 by decide,tick,tick,tick,tick]
  simp only [view,mode,second,cell,run,Int.natCast_zero,Int.add_zero]
  rw [show a+1+1=a+2 by omega,show a+1+2=a+3 by omega,show a+2+1=a+3 by omega,
    show a+2+2=a+4 by omega]
  generalize s a = b0
  generalize s (a+1) = b1
  generalize s (a+2) = b2
  generalize s (a+3) = b3
  generalize s (a+4) = b4
  decide +revert

theorem second_change (s : Row) (a : Int) (v : Three) :
    cell (plant s a v) 2 a = second (mode s a) v := by
  rw [two_ticks,written,mode,mode,untouched _ _ _ _ (by omega) (by omega) (by omega),
    untouched _ _ _ _ (by omega) (by omega) (by omega)]

private def packed (w : Nat) : Three := ⟨w.testBit 0,w.testBit 3,w.testBit 4⟩
private def put3 (w : Nat) (v : Three) := edit (edit (edit w 0 v.p) 3 v.q) 4 v.r

variable {s : Row} {a : Int} {x y z : Bool}

private theorem raw (x y z : Bool) :
    packed (context x y z) = first x y z ∧
    (evolve (context x y z) 5).testBit 0 = !z := by
  decide +revert +kernel

private theorem changed (x y z : Bool) (v : Three) :
    let w := evolve (put3 (context x y z) v) 2
    packed w = update v ∧ (w.testBit 1 == w.testBit 2) = enable x y v := by
  rcases v with ⟨b,c,d⟩
  decide +revert +kernel

private theorem extract {w : Nat} (h : Has s a 5 w) :
    packed w = view s a ∧ (w.testBit 1 == w.testBit 2) = mode s a := by
  unfold packed view mode
  rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]
  simp

theorem initial_bits (h : Has s a 11 (context x y z)) :
    view s a = first x y z ∧ cell s 5 a = !z := by
  have e := extract (w:=context x y z) (s:=s) (a:=a) (fun j hj => h j (by omega))
  have r := raw x y z
  have q := h.after (m:=1) 5 (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  exact ⟨e.1.symm.trans r.1,q.symm.trans r.2⟩

/-- Replacing the entire first result by an arbitrary triple
tests all three data dependencies and the enable computation. -/
theorem first_change (h : Has s a 11 (context x y z)) (v : Three) :
    let u := cell (plant s a v) 2
    view u a = update v ∧ mode u a = enable x y v := by
  have q := (edited (edited (edited h 0 v.p) 3 v.q) 4 v.r).after (m:=5) 2 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  have w : Has (cell (plant s a v) 2) a 5 (evolve (put3 (context x y z) v) 2) := by
    intro j hj
    rw [cell,show a+↑j+↑(2:Nat)=a+↑(2:Nat)+↑j by omega]
    exact q j hj
  have e := extract w
  exact ⟨e.1.symm.trans (changed x y z v).1,e.2.symm.trans (changed x y z v).2⟩

theorem chain (h : Has s a 11 (context x y z)) (v u : Three) :
    let b := cell (plant s a v) 2
    view b a = update v ∧ mode b a = enable x y v ∧
    cell (plant b a u) 2 a = second (enable x y v) u := by
  have e := first_change h v
  exact ⟨e.1,e.2,by rw [second_change,e.2]⟩

theorem composed (h : Has s a 11 (context x y z)) (v : Three) :
    cell (plant s a v) 4 a = second (enable x y v) (update v) := by
  have e := first_change h v
  rw [show (4:Nat)=2+2 by decide,Writeback.step_rows,two_ticks,e.1,e.2]

/-- In the low/high case the two consecutive updates are exactly a
controlled-controlled NOT of any supplied target and controls. -/
theorem toffoli (h : Has s a 11 (context false true z)) (v : Three) :
    cell (plant s a v) 4 a = (v.p ^^ (v.q && v.r)) := by
  rw [composed h]
  rcases v with ⟨p,q,r⟩
  decide +revert

theorem normal (h : Has s a 11 (context x y z)) :
    view s a = first x y z ∧
    view (cell s 2) a = update (first x y z) ∧
    mode (cell s 2) a = (!x || y) ∧
    cell s 4 a = (z ^^ (x && y)) ∧
    cell s 5 a = !z := by
  obtain ⟨initial,last⟩ := initial_bits h
  have e := first_change h (first x y z)
  have q := composed h (first x y z)
  rw [← initial,same,initial] at e q
  have tab (x y z : Bool) :
      enable x y (first x y z) = (!x || y) ∧
      second (enable x y (first x y z)) (update (first x y z)) = (z ^^ (x && y)) := by
    decide +revert
  exact ⟨initial,e.1,e.2.trans (tab x y z).1,q.trans (tab x y z).2,last⟩

end Rule30.NandFuse
