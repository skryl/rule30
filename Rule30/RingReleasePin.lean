import Rule30.RingReleasePhysical

/-! At the opening the logical z operand is concentrated at one
complemented physical site. In a comparison copy, replacing just
that site leaves exactly the prefix for the alternative input. -/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def inject (f : Program) (k : Nat) (v : Bool) : Program := fun i =>
  if i=k then { f i with z := v } else f i

def port (d : Nat) := 11+12*d
def pin (n k : Nat) := size n-size (k+1)+port (delay k)
def contact (n k : Nat) : Int := ↑(opening n k)-↑(pin n k)

theorem below {k n : Nat} (l : k<n) : pin n k<size n := by
  have b := longer l;rw [pin,port];rw [extent,width] at b ⊢;omega

theorem mark (d : Nat) (u : Inputs) : tape (packet d u) (port d)=(!u.z) := by
  have r : port d=(base d u ++ space d).length+2 := by simp [base,port,space];omega
  rw [r,tape,packet,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl

theorem spare (f : Program) (k : Nat) (v : Bool) (n : Nat) (u : n≤k) :
    board (inject f k v) n=board f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [board,ih (by omega),inject,if_neg (by omega),board]

theorem port_eq (f : Program) {k n : Nat} (h : k<n) :
    passes (board f n) (delay k) (pin n k)=(!(f k).z) := by
  rw [pin,intact _ h (by apply Nat.le_of_lt;exact later (by omega)),board,openWord,measure,
    left _ _ (by unfold port width;omega),mark]

theorem changed (f : Program) {k n : Nat} (h : k<n) (v : Bool) (i : Nat) :
    passes (board (inject f k v) n) (delay k) i =
      if i=pin n k then !v else passes (board f n) (delay k) i := by
  by_cases e : i=pin n k
  · rw [if_pos e,e,port_eq _ h,inject,if_pos rfl]
  rw [if_neg e]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases u : n=k
    · subst n
      rw [board,board,openWord,openWord,measure,measure,spare _ _ _ _ (by omega)]
      rw [pin,Nat.sub_self,Nat.zero_add] at e
      by_cases b : i<width (delay k)
      · rw [left _ _ b,left _ _ b]
        apply pins
        · simp [inject]
        · simp [inject]
        · exact fun g => False.elim (e g)
      rw [put,put,if_neg b,if_neg b]
    have r := later (show k<n by omega)
    have a : delay k≤delay n := by omega
    have q : inject f k v n=f n := by rw [inject,if_neg u]
    rw [board,board,q,release _ _ _ _ a,release _ _ _ _ a,measure]
    by_cases b : i<width (delay n)
    · rw [left _ _ b,left _ _ b]
    have j := longer (show k+1≤n by omega)
    rw [pin,extent] at e
    rw [put,put,if_neg b,if_neg b,ih (by omega) _ (by unfold pin;omega)]

theorem operand (f : Program) {k n : Nat} (h : k<n) :
    run (start f n) (opening n k) (contact n k)=(!(f k).z) := by
  have l := room h
  have m := below h
  have r := observe (board f n) (budget n k) (delay k) (pin n k)
    (by unfold budget;omega) (by unfold budget;omega)
  simp only [atTime,Cascade.frame,Int.zero_add] at r
  exact r.trans (port_eq _ h)

end Rule30.RingRelease
