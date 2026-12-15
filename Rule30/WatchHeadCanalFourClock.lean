import Rule30.WatchHeadCanalFourBoundary
import Rule30.WatchHeadCanalFourLocal

/-! Any period-four header obeys the same finite boundary equations.
The first occupied data tap gives the rightmost change after eight
ordinary ticks, so it determines the boundary score. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
open Fast (Clock)
open Ruler (frame)


def deep (x : Row) (d : Int) (t : Nat) := frame x (t+2) d ^^ frame x t d

def scene (x : Row) (d : Int) (t : Nat) : Surface :=
  ⟨frame x t (d-6),frame x t (d-5),frame x t (d-4),frame x t (d-3),
    ⟨frame x t (d-2),frame x t (d-1),frame x t d,
      frame x t (d+1),frame x (t+1) (d+1),deep x d t⟩⟩

theorem adjacent (x : Row) (d : Int) (t : Nat)
    (r : frame x (t+2) (d+1)=frame x t (d+1)) :
    frame x (t+1) d=(if deep x d t then frame x t d ^^ frame x t (d+1)
      else localRule (frame x t d) (frame x t (d+1)) (frame x (t+1) (d+1))) ∧
    (deep x d t=true → frame x t (d+1)≠frame x (t+1) (d+1) ∧ frame x t (d+1)=frame x t (d+2)) := by
  have f : ∀ a b c e g m : Bool,
      let u := localRule a b c
      let v := localRule b c e
      let w := localRule c e g
      let h := localRule u v w ^^ a
      localRule v w m=b →
      u=(if h then a ^^ b else localRule a b v) ∧ (h=true → b≠v ∧ b=c) := by decide +kernel
  rw [show t+2=t+1+1 by omega,Two.rule _ (t+1),show d+1+1=d+2 by omega,
    Two.rule _ t (d+1),Two.rule _ t (d+2),show d+1+1=d+2 by omega,show d+1+2=d+2+1 by omega] at r
  unfold deep
  rw [show t+2=t+1+1 by omega,Two.rule _ (t+1),Two.rule _ t d,Two.rule _ t (d+1),Two.rule _ t (d+2),
    show d+1+1=d+2 by omega,show d+1+2=d+2+1 by omega]
  exact f _ _ _ _ _ _ r

variable (c : Clock)

theorem stable (h : c.P=4) (t : Nat) :
    deep c.x c.d (t+1)=deep c.x c.d t := by
  have f : ∀ a b u v : Bool, (localRule a u v ^^ localRule b u v)=(a ^^ b) := by decide
  rw [deep,deep,show t+1+2=t+2+1 by omega,Two.rule _ (t+2) c.d,Two.rule _ t c.d,
    shifted c h t (c.d+1) (by omega),shifted c h t (c.d+2) (by omega)]
  exact f _ _ _ _

theorem transfer (h : c.P=4) (t : Nat) :
    (scene c.x c.d t).next=scene c.x c.d (t+1) := by
  unfold scene Surface.next Gate.next
  simp only [Two.rule c.x t (c.d-6),Two.rule c.x t (c.d-5),Two.rule c.x t (c.d-4),Two.rule c.x t (c.d-3),Two.rule c.x t (c.d-2),Two.rule c.x t (c.d-1),
    (adjacent c.x c.d t (shifted c h t _ (by omega))).1,stable c h t,show t+1+1=t+2 by omega,shifted c h t (c.d+1) (by omega)]
  congr 4 <;> omega

theorem follow (h : c.P=4) (t : Nat) :
    (scene c.x c.d 0).walk t=scene c.x c.d t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Surface.walk,ih,transfer c h]

theorem gate (h : c.P=4) (t : Nat) :
    (scene c.x c.d 0).gate.walk t=(scene c.x c.d t).gate := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Gate.walk,ih,←transfer c h];rfl

theorem score (h : c.P=4) :
    (scene c.x c.d 0).score=min 7 (c.d-c.tap 1).toNat := by
  have q : Rightmost (frame c.x 8) c.x (c.tap 1) := by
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
  by_cases g : c.tap 1=c.d-5
  · rw [if_pos (by rw [←g];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  by_cases u : c.tap 1=c.d-6
  · rw [if_pos (by rw [←u];exact q.1)]
    omega
  rw [if_neg (fun hn => hn (q.2 _ (by omega)))]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
