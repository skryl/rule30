import Rule30.LampStopMeterOverflowBoard

/-!
The output reaches the specified port with unmodified western
continuation. The same holds after flipping just the high result.
The eastern register keeps running from that result.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open Ruler (frame)
open HiddenTile (Strip)
open HiddenTile.Fir (view_run)
set_option maxHeartbeats 17000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {c : Choice} {x y : Row} {j : Int} {k t : Nat}

private theorem unaltered (p : Int) (f : Nat → Nat)
    (l : ∀z : Int,z<p → x z=y z)
    (h : ∀u<t,Strip (frame x u) p 2 (f u))
    (g : ∀u<t,Strip (frame y u) p 2 (f u)) :
    ∀z : Int,z<p → frame x t z=frame y t z := by
  induction t with
  | zero => rwa [Ruler.origin,Ruler.origin]
  | succ t ih =>
    have a := ih (fun i r => h i (by omega)) (fun i r => g i (by omega))
    have b : ∀z : Int,z<p+2 → frame x t z=frame y t z := by
      intro z e
      by_cases w : z<p
      · exact a _ w
      obtain ⟨q,u⟩ := Int.le.dest (by omega : p≤z)
      rw [←u,h _ (by omega) _ (by omega),g _ (by omega) _ (by omega)]
    intro z e
    rw [drift,drift,b _ (by omega),b _ (by omega),b _ (by omega)]

theorem westernSame (h : Controlled c x k) (e : Bool) :
    ∀z : Int,z< -↑c.ray →
      frame (changed (frame x 5) e) (c.ticks-5) z=frame x c.ticks z := by
  have d : changed (frame x 5) false=frame x 5 := by funext r;simp [changed]
  have a := duration c
  have u := unaltered (-↑c.ray) (fun i => c.pilot (5+i))
    (by intro i l;rw [changed,changed,if_neg (by omega),if_neg (by omega)])
    (h.after e) (h.after false)
  rwa [d,←Ruler.add,Nat.add_sub_of_le (by omega : 5≤c.ticks)] at u

theorem arrival (h : Controlled c (axis x j) k) (e : Bool) :
    let z := run (edited x j e) (c.ticks-5)
    z j=(c.bit k ^^ e ^^ c.accept) ∧ ∀i : Int,i<j → z i=run x c.ticks i := by
  have a := duration c
  constructor
  · have q := h.signal e
    rw [←viewEdit,frame,view_run,HiddenTile.Fir.view,
      show j+43+(-↑c.ray+↑(c.ticks-5:Nat))=j by omega] at q
    exact q
  intro i l
  have q := westernSame h e (i-j-↑c.ray) (by omega)
  rw [←viewEdit,frame,view_run,HiddenTile.Fir.view,frame,axis,view_run,HiddenTile.Fir.view,
    show j+43+(i-j-↑c.ray+↑(c.ticks-5:Nat))=i by omega,
    show j+38+(i-j-↑c.ray+↑c.ticks)=i by omega] at q
  exact q

theorem port (c : Choice) (j : Int) (y : Row) (k : Nat) (e : Bool) :
    let z := run (edited (mount c j y k) j e) (c.ticks-5)
    z j=(c.bit k ^^ e ^^ c.accept) ∧ ∀i : Int,i<j → z i=y i := by
  obtain ⟨q,w⟩ := arrival (installed c j y k) e
  exact ⟨q,fun i l => (w i l).trans (common c j y k i l)⟩

theorem normal (c : Choice) (j : Int) (y : Row) (k : Nat) :
    let z := run (mount c j y k) c.ticks
    z j=(c.bit k ^^ c.accept) ∧ ∀i : Int,i<j → z i=y i := by
  have d := duration c
  have v := port c j y k false
  dsimp only at v
  rwa [unchanged,←run_add,Nat.add_sub_of_le (by omega : 5≤c.ticks),Bool.xor_false] at v

theorem retained (c : Choice) (j : Int) (y : Row) (k : Nat) (e : Bool) :
    let z := HiddenTile.Fir.view (edited (mount c j y k) j e) (j+43)
    Shows z (result k e) ∧ Runs (frame z 98299) (result k e) ∧
      ∀t,fires (frame (frame z 98299) t) ↔ t%98304=0 := by
  dsimp only
  rw [viewEdit]
  have h := (installed c j y k).restart e
  exact ⟨h.showing,h.next.runs,h.next.exact⟩

end Rule30.Grid.Revisit.Visit.Three.Overflow
