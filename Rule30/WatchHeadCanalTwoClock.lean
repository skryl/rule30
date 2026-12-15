import Rule30.WatchHeadCanalTwoBoundary

/-! Any period-two header obeys the same finite boundary equations.
The first occupied data tap gives the rightmost change after four
ordinary ticks, so it determines the boundary score. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Two
open Fast (Clock)
open Ruler (frame)

def scene (x : Row) (d : Int) (t : Nat) : Surface :=
  ⟨frame x t (d-4),frame x t (d-3),
    ⟨frame x t (d-2),frame x t (d-1),frame x t d,frame x t (d+1),frame x (t+1) (d+1)⟩⟩

theorem rule (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=localRule (frame x t i) (frame x t (i+1)) (frame x t (i+2)) := by
  rw [frame,run,Rule30.step,frame,frame,frame]
  congr 2 <;> omega

variable (c : Clock)

theorem periodic (h : c.P=2) (t : Nat) (i : Int) (l : c.d≤i) :
    frame c.x (t+2) i=frame c.x t i := by
  rw [Nat.add_comm,←h,Ruler.add]
  exact Ruler.same c.H _ _ l

theorem adjacent (h : c.P=2) (t : Nat) :
    frame c.x (t+1) c.d=localRule (frame c.x t c.d) (frame c.x t (c.d+1))
      (frame c.x (t+1) (c.d+1)) := by
  have f : ∀ a b k m n : Bool, localRule (localRule a b k) (localRule b k m) n=a →
      localRule a b k=localRule a b (localRule b k m) := by decide +kernel
  have r := periodic c h t c.d (by omega)
  rw [show t+2=t+1+1 by omega,rule,rule _ t c.d,rule _ t (c.d+1),
    show c.d+1+1=c.d+2 by omega] at r
  rw [rule,rule,show c.d+1+1=c.d+2 by omega]
  exact f _ _ _ _ _ r

theorem transfer (h : c.P=2) (t : Nat) :
    (scene c.x c.d t).next=scene c.x c.d (t+1) := by
  unfold scene Surface.next Gate.next
  simp only [rule c.x t (c.d-4),rule c.x t (c.d-3),rule c.x t (c.d-2),rule c.x t (c.d-1),
    adjacent c h t,show t+1+1=t+2 by omega,periodic c h t (c.d+1) (by omega)]
  congr 4 <;> omega

theorem follow (h : c.P=2) (t : Nat) :
    (scene c.x c.d 0).walk t=scene c.x c.d t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Surface.walk,ih,transfer c h]

theorem gate (h : c.P=2) (t : Nat) :
    (scene c.x c.d 0).gate.walk t=(scene c.x c.d t).gate := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Gate.walk,ih,←transfer c h];rfl

theorem score (h : c.P=2) :
    (scene c.x c.d 0).score=min 5 (c.d-c.tap 1).toNat := by
  have q : Rightmost (frame c.x 4) c.x (c.tap 1) := by
    have v := c.change 1
    rw [Clock.row,h] at v
    exact v
  have l : c.tap 1<c.tap 0 := c.decrease 0
  have p : c.tap 0≤c.d := by unfold Clock.tap;omega
  rw [Surface.score,follow c h]
  simp only [scene,Ruler.origin]
  by_cases a : c.tap 1=c.d-1
  · rw [if_pos (by rw [←a];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  by_cases b : c.tap 1=c.d-2
  · rw [if_pos (by rw [←b];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  by_cases e : c.tap 1=c.d-3
  · rw [if_pos (by rw [←e];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  by_cases f : c.tap 1=c.d-4
  · rw [if_pos (by rw [←f];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Two
