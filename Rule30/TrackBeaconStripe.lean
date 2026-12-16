import Rule30.TrackBeaconWindow

/-! Prepare a terminal alternating stripe at all negative
laboratory sites. This inverse uses only length and threshold. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Station
open Ruler (frame)
set_option Elab.async false

def inverse (t : Nat) : Nat → Nat → Bool
  | 0 => fun i => decide (i%2=0)
  | u+1 => fun i => (ladder t (inverse (t+1) u) (i+1)).1

def board (k : Nat) (w : Bits) : Row := fun i =>
  if i<port w.length k then inverse 0 (cutoff w.length k) (port w.length k-i-1).toNat
  else raw k w i

theorem upper (k : Nat) (w : Bits) (t : Nat) :
    ∀i≥port w.length k,frame (board k w) t i=frame (raw k w) t i := by
  apply Ruler.same
  intro i l
  rw [board,if_neg (by omega)]

variable {w : Bits} {k t : Nat}

theorem stableView (h : View (raw k w) w.length k t) : View (board k w) w.length k t := by
  intro i l a
  rw [upper _ _ _ _ l,h i l a]

theorem premature (k : Nat) (l : t<start w) : ¬fires (run (board k w) t) := by
  apply quiet (stableView (first k l))
  have h := List.count_le_length (a:=true) (l:=w)
  unfold start at l;unfold cutoff reserve;omega

theorem trace (h : k≤w.count true) (t u : Nat) (e : t+u=cutoff w.length k) :
    ∀i : Nat,frame (board k w) t (port w.length k-↑i-1)=inverse t u i := by
  induction t generalizing u with
  | zero =>
    intro i
    rw [Ruler.origin,board,if_pos (by omega),show u=cutoff w.length k by omega,
      show (port w.length k-(port w.length k-↑i-1)-1).toNat=i by omega]
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact recover (protect (stableView (waiting h (by omega))) (by omega))
      (y:=inverse (t+1) u) z

theorem lock (h : k≤w.count true) (u : Nat) (i : Int) (hi : i≤ -1) :
    run (board k w) (cutoff w.length k+u) i=decide (i%2=1) := by
  induction u generalizing i with
  | zero =>
    have z := trace h (cutoff w.length k) 0 rfl (-i-1).toNat
    rw [frame,port,show -↑(cutoff w.length k)-↑(-i-1).toNat-1+↑(cutoff w.length k)=i by omega,
      inverse] at z
    rw [Nat.add_zero,z]
    dsimp only
    by_cases e : i%2=1
    · rw [decide_eq_true e,decide_eq_true (by omega)]
    rw [decide_eq_false e,decide_eq_false (by omega)]
  | succ u ih =>
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=1 by omega),
      decide_eq_true (show (i+1)%2=1 by omega)]
    rfl

theorem silent (h : k≤w.count true) (t : Nat) : ¬fires (run (board k w) t) := by
  by_cases l : t<cutoff w.length k
  · exact quiet (stableView (waiting h l)) l
  rintro ⟨j,_,e,z⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have a := z 0 (by decide)
  have b := z 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero,lock h u j e] at a
  have g : j%2≠1 := by intro c;rw [decide_eq_true c] at a;contradiction
  rw [Int.natCast_one,lock h u _ (by omega),decide_eq_true (by omega)] at b
  contradiction

end Rule30.TrackBeacon.Line
