import Rule30.CompassQueueFlareDriftGridBend

/-! An edit is applied before reading that tick. Delay the next arrival by exactly one period, even when editing the last displayed command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)
open Packet (Has)
variable {a : Int} {k : Nat}

def edit (x : Row) (j q : Nat) := Copy.flip (run x (date j)) (point q)
def after (x : Row) (j q : Nat) := splice (trace x 2) (trace (edit x j q) 2) (date j)

theorem Panel.high {y : Nat} {l : List Nat} {p : Int}
    (h : Panel 9 x (edge q) p l) (g : l.all (fun v => v.testBit 1)=true)
    (e : p%143=(130+39*↑y)%143) (j : Nat) (l0 : y<3) :
    x 2=clock (date j+y) := by
  by_cases b : q=0
  · subst q
    have a := List.all_eq_true.mp g _ h.2
    rw [Center.word_bit _ _ (by decide)] at a
    rw [show x 2=true from a,clock,same (j:=131+39*↑y) (by unfold date;omega)]
    have u : ∀k : Fin 3,bit (131+39*↑k.val)=true := by decide
    exact (u ⟨y,by omega⟩).symm
  rw [h.1 _ (by unfold edge shift;omega),clock]
  exact same (by unfold date edge shift;omega)

theorem OnGrid.early (h : OnGrid x q) (j : Nat) (l : t<3) :
    run (Copy.flip x (point q)) t 2=clock (date j+t) := by
  have r := h.toggle.move (d:=false) (r:=[34,370]) (by decide +kernel)
  have s := r.move (d:=false) (r:=[118,286,374]) (by decide +kernel)
  simp only [back,Bool.false_eq_true,if_false,Int.sub_zero] at r s
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with a|a|a <;> subst t
  · exact h.toggle.high (by decide) (by decide) j (by decide)
  · exact r.high (by decide) (by decide) j (by decide)
  exact s.high (by decide) (by decide) j (by decide)

theorem OnGrid.changed (h : OnGrid x q) (l : 3≤t) :
    Wave (run (Copy.flip x (point q)) t) (site (33*q)) (6+t) := by
  have r := h.delayed.run (t-3)
  rw [←run_add,show 3+(t-3)=t by omega,show 9+(t-3)=6+t by omega] at r
  exact r

theorem drive.late (h : drive x n) (e : j≤n) :
    Hit (after x j (n-j)) (date n+11) := by
  have p := h.panel e
  have h0 := h.first
  have g : clock (date n+11)=true ∧ clock (date n+11-1)=false := by
    rw [clock,clock,same (i:=40+39*↑(date n+11:Nat)) (j:=40+39*↑(date n)) (by omega),
      same (i:=40+39*↑(date n+11-1:Nat)) (j:=40+39*↑(date n-1:Nat)) (by unfold date;omega)]
    exact ⟨h0.2.2.1,h0.2.2.2.2⟩
  refine ⟨?_,?_,g.1,by omega,g.2⟩
  · intro t l
    rw [after,splice]
    split
    · exact h0.1 _ (by unfold date at *;omega)
    next b =>
      rw [trace,edit]
      by_cases u : t-date j<3
      · have v := p.early j u
        rwa [show date j+(t-date j)=t by omega] at v
      by_cases a : t=date n+11-1
      · rw [show clock t=false by rw [a];exact g.2]
        exact Column.contact (p.changed (by omega : 3≤t-date j))
          (by unfold flightTime;unfold date at *;omega)
      rw [Column.incoming (p.changed (by omega : 3≤t-date j)) (by unfold flightTime;unfold date at *;omega),
        Column.idle,clock]
      exact same (by unfold Column.offset site date;unfold date at b;omega)
  rw [after,splice,if_neg (by unfold date;omega),trace,edit]
  exact Column.contact (p.changed (by unfold date;omega : 3≤date n+11-date j))
    (by unfold date flightTime;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
