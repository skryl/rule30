import Rule30.CompassWatchRun

/-!
At most one hundred extra silent passes put all finite programs
on the same 101-site background in the same phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

def sample : Command := ⟨false,false⟩
def invert : Command := ⟨false,true⟩
def set (b : Bool) : Command := ⟨true,b⟩
def padded (p : Program) (n i : Nat) := if i<n then p i else set false
def bound (n : Nat) := 101*((n+100)/101)
def compile (p : Program) (n w : Nat) := row (padded p n) (bound n) w

theorem bounds (n : Nat) : n≤bound n ∧ bound n≤n+100 := by
  unfold bound
  omega

variable {n i : Nat} {p : Program}

theorem pad_hist (p : Program) (s : Nat) (le : i≤n) :
    history (padded p n) s i=history p s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,history,padded,if_pos (by omega),ih (by omega)]

theorem pad_answer (p : Program) (s : Nat) (lt : i<n) :
    answer (padded p n) s i=answer p s i := by
  rw [answer,answer,pad_hist _ _ (by omega),padded,if_pos lt]

theorem active (p : Program) (w : Nat) (lt : i<n) :
    At p w i (compile p n w) := by
  have h := finite (padded p n) Schedule.bare w (Nat.lt_of_lt_of_le lt (bounds n).1)
  obtain ⟨⟨u,a⟩,r⟩ := h
  rw [padded,if_pos lt] at a
  rw [pad_hist p _ (by omega)] at r
  exact ⟨⟨_,a⟩,r⟩

theorem reports (p : Program) (n w t : Nat) :
    detector.fires (run (compile p n w) t) ↔
      ∃ i<n, t=2634*i+953 ∧ answer p (startWord w) i=true := by
  rw [compile,reportsFinite]
  constructor
  · rintro ⟨i,_,rfl,h⟩
    by_cases e : i<n
    · rw [pad_answer p _ e] at h
      exact ⟨i,e,rfl,h⟩
    rw [answer,padded,if_neg e] at h
    contradiction
  rintro ⟨i,lt,rfl,h⟩
  exact ⟨i,Nat.lt_of_lt_of_le lt (bounds n).1,rfl,(pad_answer p _ lt).trans h⟩

theorem left (p : Program) (n w : Nat) (j : Int)
    (lo : j< -65850*bound n) : compile p n w j=stock 0 j := by
  apply recover_left _ (2634*bound n) (-↑(2634*bound n:Nat)) _ _ (by omega)
  intro k hk
  rw [frame,compile,←epoch,(ending (padded p n) (bound n) w).plain _ (by omega),stock,stock]
  apply bit.same
  unfold bound
  omega

theorem right (p : Program) (n w : Nat) (j : Int) (hi : w.log2+203≤j) :
    compile p n w j=false := by
  rw [compile,row,start,if_neg (by omega),input,seed,if_neg (by omega)]
  exact Watched.short w _ (by omega)

theorem independent (p : Program) (n a b : Nat) (j : Int) (hi : j<202) :
    compile p n a j=compile p n b j := by
  rw [compile,compile,row,row,start,start]
  split
  · rfl
  rw [input,input,seed,seed,if_pos hi,if_pos hi]

theorem data (p : Program) (n w i : Nat) :
    compile p n w (202+i)=w.testBit i := by
  rw [compile,row,start,if_neg (by omega),input,seed,if_neg (by omega),
    show (202+(i:Int)-202).toNat=i by omega]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
