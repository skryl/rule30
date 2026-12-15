import Rule30.DoubleRelayFoldEdit

/-!
Follow an arbitrary later pass by its geometric index, on either
side of a single earlier intervention. No dependent low bit is
part of the geometric layout.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At flow low)
open Recurrent

def height (k i : Nat) := k/2^i
def delay (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => delay k i+turn (height k i)
def liveBit (k : Nat) (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => mix (low (height k i)) (liveBit k q i)

variable {x z w : Row} {m a n i k u : Nat} {b q r : Bool} {ds rs : Tape}

theorem half (k i : Nat) : height k (i+1)=height k i/2 := by
  rw [height,height,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem invert (k i : Nat) (q : Bool) : liveBit k (!q) i=(!liveBit k q i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [liveBit,liveBit,ih,complement]

theorem walk (h : At m z (front k) q) (p : 0<height k i) :
    At m (run z (delay k i)) (front (height k i)) (liveBit k q i) := by
  induction i with
  | zero => rw [height,Nat.pow_zero,Nat.div_one];exact h
  | succ i ih =>
    rw [half] at p
    rw [delay,run_add,half,liveBit]
    exact rearm (ih (by omega)) p

theorem current (h : At m z (front k) q) :
    Live m (begin 0 (sum k q)) z ∧
    run z (when (k/2)) (whereAt m (k/2))=mix (low k) q := by
  have v : At m z (bank 0 (k/2) (low k)) q := by rw [bank,Nat.zero_add];exact h
  have r := pin v
  rw [Nat.zero_add] at r
  have s := start (k:=.debit 0 (k/2) (low k)) v
  rw [Part.start,Part.half] at s
  exact ⟨s,r⟩

theorem propagate (h : At m x (bank a n b) q) (p : 0<height (a+n) i) :
    let d := delay (a+n) i
    let j := height (a+n) i
    let y := run x (round a n+d)
    let v := run (edit m (a+n) n x) (2+65*(a+n)+d)
    let s := Wire.site m (front j).length
    let f := fun z => run z (when (j/2)) (whereAt m (j/2))
    v s=(!y s) ∧ f v=(!f y) ∧
    Live m (begin 0 (sum j (y s))) y ∧ Live m (begin 0 (sum j (!y s))) v := by
  have t : 0<a+n := by unfold height at p; exact Nat.pos_of_ne_zero (by
    intro e;rw [e,Nat.zero_div] at p;omega)
  have e := walk (returnAt h t).1 p
  have g := walk (restart (changed h) t).1 p
  rw [invert] at g
  dsimp only
  rw [run_add,run_add,run_add x,e.bit,g.bit,(current e).2,(current g).2,
    complement]
  exact ⟨rfl,rfl,(current e).1,(current g).1⟩

theorem synchronized (h : At m x ds q) (v : At m (run x u) rs r) :
    u+13*rs.length=13*ds.length ∧ flow rs r=flow ds q := by
  have d := (h.east.run u).unique v.east
  have l : u+13*rs.length=13*ds.length := by
    have := h.le;have := v.le;unfold Wire.right at d;omega
  have e := v.openKey.2
  rw [←run_add,l,h.openKey.2] at e
  exact ⟨l,e.symm⟩

theorem history (h : At m x ds q) (v : At m (run x u) (bank a n b) r) :
    Window.History x (u+when n) (whereAt m (a+n)) (!flow ds q) (Wire.time m ds.length) := by
  obtain ⟨f,g⟩ := synchronized h v
  have d := offset a n b
  apply Window.splice h.report (by unfold Wire.time;omega)
    (by unfold whereAt Wire.site Window.center;have := Window.pinLarge (Wire.horizon m);omega)
  have z := (written v).1.forcedReport
  rw [Wire.copy,carries,complement] at z
  rw [show Wire.time m ds.length-(u+when n)=
      2+13*(levels (a+n)).length+Window.lag (Wire.horizon m) by unfold Wire.time;omega,
    ←g,bank,through,carries,run_add,when,run_add]
  exact z

def visit (a y i : Nat) := round a (y/4)+delay (a+y/4) i

theorem later (a y i : Nat) (p : 0<height (a+y/4) i) :
    let m := width a y
    let k := height (a+y/4) i
    let t := visit a y i
    let x := input a y
    let z := run x t
    let s := Wire.site m (front k).length
    Live m (begin 0 (sum k (z s))) z ∧
      Window.History x (t+when (k/2)) (whereAt m (k/2)) (!answer a y) (date a y) := by
  have d : 0<a+y/4 := by
    unfold height at p
    exact Nat.pos_of_ne_zero (by intro e;rw [e,Nat.zero_div] at p;omega)
  have h : At (width a y) (input a y) (bank a (y/4) (low (y/2))) (low y) := supply _ _
  have v := walk (returnAt h d).1 p
  rw [←run_add,← visit] at v
  let k := height (a+y/4) i
  have e : At (width a y) (run (input a y) (visit a y i)) (bank 0 (k/2) (low k))
      (liveBit (a+y/4) (mix (low (y/2)) (low y)) i) := by rw [bank,Nat.zero_add];exact v
  have w := history (supply a y) e
  rw [Nat.zero_add,output] at w
  dsimp only
  rw [v.bit]
  exact ⟨(current v).1,w⟩

end Rule30.Two.Feedback.Five.Watch.Fold
