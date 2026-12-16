import Rule30.CompassQueueFlareDriftGridDetail

/-! Change the displayed low itself. Three ticks later the pulse belongs to the flight class eleven ticks behind its previous schedule. -/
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

def edge (q : Nat) : Int := 1+shift q
def point (q : Nat) : Int := 2+shift q
def OnGrid (x : Row) (q : Nat) := Panel 10 x (edge q) (Flare.phase 17) (listAt 17)

theorem drive.panel (h : drive x n) (l : j≤n) : OnGrid (run x (date j)) (n-j) := by
  have r := detail (h.route l) (t:=17) (by decide)
  rw [slideRun,←run_add,show 1177+858*j+17=date j by unfold date;omega,
    show center 9 17=1 by decide,Panel,slideWord] at r
  refine ⟨?_,r.2⟩
  intro i b
  have z := r.1 (i-shift (n-j)) (by unfold edge at b;omega)
  rw [slide,Int.sub_add_cancel] at z
  rw [z];congr 1;unfold edge;omega

theorem flipped (x : Row) (a : Int) (k : Nat) :
    word (Copy.flip x (a+1)) a k = (word x a k ^^^ 2^1)%2^k := by
  apply Cut.packedWord
  intro i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,Center.word_bit _ _ l,Copy.flip]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem OnGrid.toggle (h : OnGrid x q) :
    Panel 9 (Copy.flip x (point q)) (edge q) 130 [334,494] := by
  constructor
  · intro i l
    rw [Copy.flip,if_neg (by unfold edge at l;unfold point;omega)]
    exact h.1.phase (r:=130) (by decide) _ l
  have e := h.2
  change word x (edge q) 10 ∈ [332,492,844,1004] at e
  rw [show point q=edge q+1 by unfold edge point;omega,flipped,
    ←Port.shrink x _ 10 9 (by decide)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with a|a|a|a <;> rw [a] <;> decide

theorem recoverWave (h : Panel 9 x (edge q) 247 [146,274,402,418]) :
    Wave x (site (33*q)) 9 := by
  have eq : center (site (33*q)) 9=edge q+4 := by unfold center site edge shift;omega
  have z : Has x (edge q) 9 (word x (edge q) 9) := fun _ l => Center.word_bit _ _ l
  have e := h.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rw [Wave,eq]
  constructor
  · intro r l
    by_cases f : r<edge q
    · rw [h.1 r f];exact same (by unfold Flare.phase;omega)
    have a : ∀v : Fin 4, (word x (edge q) 9).testBit v.val=bit (247+↑v.val) := by
      rcases e with u|u|u|u <;> rw [u] <;> decide
    have c := a ⟨(r-edge q).toNat,by omega⟩
    dsimp only at c
    rw [z _ (by omega),show edge q+↑(r-edge q).toNat=r by omega] at c
    rw [c];exact same (by unfold Flare.phase;omega)
  rw [Cut.chip z (r:=4) (by omega) (by decide)]
  rcases e with u|u|u|u <;> rw [u] <;> decide

theorem OnGrid.delayed (h : OnGrid x q) :
    Wave (run (Copy.flip x (point q)) 3) (site (33*q)) 9 := by
  have r := h.toggle.move (d:=false) (r:=[34,370]) (by decide +kernel)
  have s := r.move (d:=false) (r:=[118,286,374]) (by decide +kernel)
  have t := s.move (d:=false) (r:=[146,274,402,418]) (by decide +kernel)
  simp only [back,Bool.false_eq_true,if_false,Int.sub_zero] at t
  exact recoverWave t

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
