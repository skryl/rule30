import Rule30.ClockAlarmGate

/-!
A stationary marker never occurs in the twelve phases of the
periodic tail. The last moving packet has the same effect on its
lower neighbors as this background until the precise delivery tick.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open ClockSelector.Background (tile sky)
open Quad.Glider.Courier (Below)
open ClockSelector (effective)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem absent : ∀ t : Fin 12, ∀ i : Fin 456,
    (List.range 8).any (fun k => (tile t.val).testBit ((i.val+456-k)%456) != mark k) = true := by
  decide +kernel

theorem blank (t : Nat) (i : Int) : ¬Hit (sky t) i := by
  have u := absent ⟨t%12,by omega⟩ ⟨(i%456).toNat,by omega⟩
  obtain ⟨k,h,f⟩ := List.any_eq_true.mp u
  have lt := List.mem_range.mp h
  intro hit
  have e := hit k lt
  dsimp only [sky,tile] at e
  dsimp only [tile] at f
  rw [Nat.mod_mod,show ((i%456).toNat+456-k)%456=((i-↑k)%456).toNat by omega,e] at f
  simp at f

theorem clock_port (t : Nat) {j : Int} (align : j%456 = 0) :
    Port (sky t) j = effective (tile t) := by
  rw [Port,sky,sky,align,show (j+1)%456=1 by omega]
  rfl

theorem time_shift (t u : Nat) : frame (sky t) u = sky (t+u) := by
  induction u with
  | zero => rw [Ruler.origin,Nat.add_zero]
  | succ u ih => rw [Ruler.add,ih,ClockSelector.Background.forward,Nat.add_assoc]

theorem period (t : Nat) (d : Nat) (h : d%12=0) : sky (t+d) = sky t := by
  funext i
  rw [sky,sky,tile,tile,show (t+d)%12=t%12 by omega]

variable {x y : Row} {j : Int}

theorem next_low (h : Below x y j) (v : Port x j = Port y j) :
    Below (frame x 1) (frame y 1) j := by
  intro i hi
  have a := congrArg Prod.fst v
  have b := congrArg Prod.snd v
  dsimp only [Port] at a b
  rw [Quad.Glider.Courier.tick,Quad.Glider.Courier.tick,localRule,localRule,h i hi]
  by_cases eq : i+1=j
  · rw [show i+2=j+1 by omega,eq,b]
  rw [h (i+1) (by omega)]
  by_cases e : i+2=j
  · rw [e,a]
  rw [h (i+2) (by omega)]

theorem idle {n : Nat} (h : Below x (sky 0) j)
    (e : ∀ t<n, Port (frame x t) j = Port (sky t) j) (t : Nat) (ht : t≤n) :
    Below (frame x t) (sky t) j := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    rw [Ruler.add,← ClockSelector.Background.forward]
    exact next_low (ih (by omega)) (e t (by omega))

theorem not_hit {i : Int} {t : Nat}
    (h : Below x (sky t) j) (u : i<j) : ¬Hit x i := by
  intro z
  apply blank t i
  intro k l
  rw [← h _ (by omega)]
  exact z k l

end Rule30.ClockAlarm
