import Rule30.CompassQueueFlareDriftGridRestore

/-! Reset on any ordinary high. Including the new first row, the marker at +4 distinguishes a fresh low from a pulse already in transit. -/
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

def phaseBit (x : Row) (q : Nat) := x (4+shift q) && x (6+shift q)
def Reading (x : Row) (q : Nat) (b : Bool) :=
  Site x q (x (6+shift q)) ∧ phaseBit x q=b

theorem opened (h : Cut.PulseAt x 9 b) : run x 17 4=true := by
  have r := (detail h (t:=17) (by decide)).2
  change word (run x 17) 1 10 ∈ [332,492,844,1004] at r
  have k : (word (run x 17) 1 10).testBit 3=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with g|g|g|g <;> rw [g] <;> decide
  exact (Center.word_bit _ _ (by decide : 3<10)).symm.trans k

theorem arrival (h : Cut.PulseAt (slide x (shift q)) 9 b) :
    Reading (run x 17) q b := by
  have r := visible h
  have o := opened h
  rw [slideRun] at r o
  refine ⟨⟨?_,r.2.1,rfl,?_⟩,?_⟩
  · have u := r.1 (0-shift q) (by unfold shift;omega)
    rw [slide,Int.sub_add_cancel,same (j:=129) (by unfold shift Flare.phase;omega)] at u
    exact u.trans (by decide)
  · intro v l
    have g := r.1 (2+shift v-shift q) (by unfold shift;omega)
    rw [slide,Int.sub_add_cancel,same (j:=131) (by unfold shift Flare.phase;omega)] at g
    exact g.trans (by decide)
  rw [phaseBit,show run x 17 (4+shift q)=true from o,Bool.true_and]
  exact r.2.2

theorem drive.digital (h : drive x n) (l : j≤n) :
    Reading (run x (date j)) (n-j) (odd j) := by
  have e := arrival (h.route l)
  rw [←run_add,show 1177+858*j+17=date j by unfold date;omega] at e
  exact e

theorem Blank.initial (h : Blank x q) :
    Reading (Copy.flip x (point q)) q false := by
  refine ⟨⟨?_,?_,rfl,?_⟩,?_⟩
  · rw [Copy.flip,if_neg (by unfold point shift;omega),h _ (by unfold edge shift;omega),
      same (j:=129) (by unfold edge shift;omega)]
    decide
  · rw [Copy.flip,if_pos (by rfl),show x (2+shift q)=true from h.high];rfl
  · intro u l
    rw [Copy.flip,if_neg (by unfold point shift;omega),h _ (by unfold edge shift;omega),
      same (j:=131) (by unfold edge shift;omega)]
    decide
  rw [phaseBit,Copy.flip,if_neg (by unfold point;omega),h _ (by unfold edge;omega),
    same (j:=133) (by unfold edge;omega),show bit 133=false by decide,Bool.false_and]

theorem Blank.all (h : Blank x q) (e : i≤q) :
    Reading (run (Copy.flip x (point q)) (858*i)) (q-i) (odd i) := by
  by_cases l : i=0
  · subst i
    rw [Nat.mul_zero,run,Nat.sub_zero]
    exact h.initial
  have r := arrival (h.again (by omega) e)
  rwa [←run_add,show 858*i-17+17=858*i by omega] at r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
