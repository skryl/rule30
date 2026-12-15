import Rule30.HiddenTileBalanceCapture

/-!
Effective encoding and all-tick detector for strict population
comparison. The same 13-site detector works for every threshold
and every finite word. The encoder uses fixed data packets. It
calibrates the timing stripe from the length and threshold alone.
-/
namespace Rule30.HiddenTile.Balance
open Ruler (frame)

variable {k t : Nat} {w : List Bool}

theorem trace (h : k≤w.count true) (t u : Nat) (e : t+u=time k w.length) :
    ∀ i : Nat, frame (board k w) t (port k w.length-↑i-1)=Station.rewind t u i := by
  induction t generalizing u with
  | zero =>
    intro i
    rw [Ruler.origin,board,if_pos (by omega),show u=time k w.length by omega,
      show (port k w.length-(port k w.length-↑i-1)-1).toNat=i by omega]
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact Station.recover (shield h (by omega)) (y:=Station.rewind (t+1) u) z

theorem stripe (h : k≤w.count true) (u : Nat) (i : Int) (hi : i≤ -7) :
    run (board k w) (time k w.length+u) i=decide (i%2=1) := by
  induction u generalizing i with
  | zero =>
    have z := trace h (time k w.length) 0 rfl (-i-1).toNat
    rw [frame,port,show -↑(time k w.length)-↑(-i-1).toNat-1+↑(time k w.length)=i by omega,
      Station.rewind,Station.target] at z
    rw [Nat.add_zero,z]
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

theorem silent (h : k≤w.count true) (t : Nat) : ¬detector.fires (run (board k w) t) := by
  by_cases early : t<time k w.length
  · exact before h early
  rw [fires]
  intro bad
  have f := bad 5 (by decide)
  have g := stripe h (t-time k w.length) (-7) (by decide)
  rw [show time k w.length+(t-time k w.length)=t by omega] at g
  rw [frame,show (-12:Int)-↑t+↑(5:Nat)+↑t= -7 by omega,g] at f
  exact Bool.false_ne_true f.symm

def base (k n : Nat) : Int := -4*↑(time k n)-8

def patch (k : Nat) (w : List Bool) :=
  List.ofFn fun i : Fin (launch k w.length+234-base k w.length).toNat =>
    board k w (base k w.length+↑i.val)

def code (k : Nat) : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun w => base k w.length
  data := patch k

theorem left (k : Nat) (w : List Bool) (i : Int) (hi : i<base k w.length) :
    board k w i=decide (i%2=1) := by
  unfold base at hi
  rw [board,if_pos (by unfold port;omega),Station.tail _ _ _ (by unfold port;omega)]
  by_cases l : i%2=1
  · rw [decide_eq_true l,decide_eq_true (by unfold port;omega)]
  rw [decide_eq_false l,decide_eq_false (by unfold port;omega)]

theorem right (k : Nat) (w : List Bool) (i : Int) (hi : launch k w.length+234≤i) :
    board k w i=(tile false).testBit ((i-launch k w.length)%26).toNat := by
  rw [board,if_neg (by unfold launch at hi;omega),raw]
  rw [if_neg (by omega),if_neg (by omega)];rfl

theorem encoded (k : Nat) (w : List Bool) : (code k).row w=board k w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i hi
    rw [left _ _ _ hi]
    have e : ∀ j, Station.code.left.read j=decide (j%2=0) := by
      intro j
      simp only [Station.code,Period.read,List.get_eq_getElem]
      by_cases g : j%2=0
      · simp [g]
      simp [show j%2=1 by omega]
    rw [e]
    unfold base at *
    by_cases g : i%2=1
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have g : base k w.length≤launch k w.length := by unfold launch port base;omega
  rw [right _ _ _ (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

theorem correct (k : Nat) (w : List Bool) :
    detector.eventually ((code k).row w) ↔ w.count true<k := by
  rw [encoded]
  constructor
  · rintro ⟨t,f⟩
    exact Nat.lt_of_not_ge fun h => silent h t f
  intro h
  exact ⟨_,capture h⟩

def belowHalf : Encoding where
  left := Station.code.left
  right := Station.code.right
  start := fun w => base ((w.length+1)/2) w.length
  data := fun w => patch ((w.length+1)/2) w

theorem minority (w : List Bool) :
    detector.eventually (belowHalf.row w) ↔ 2*w.count true<w.length := by
  change detector.eventually ((code ((w.length+1)/2)).row w) ↔ _
  rw [correct];omega

end Rule30.HiddenTile.Balance
