import Rule30.WatchHeadCanalCompareCode

/-! An arbitrary list of western control bits. Until the first
report the next bit arrives at site 0 without external input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)

def control : List Bool → Rail
  | [] => ground 0
  | b::bs => shove (control bs) b

def West (x : Row) (bs : List Bool) := ∀ i : Nat, x (-↑i)=control bs i

private theorem solves (r : Rail) (c : Bool) (i : Nat) :
    localRule (shove r c (i+1)) (shove r c i) (pairs r (c,false) i).2=r i := by
  rw [shove,shove,pairs]
  change localRule (localRule (r i) _ _) _ _=r i
  cases pairs r (c,false) i with
  | mk a b => cases a <;> cases b <;> cases r i <;> rfl

variable {b : Bool} {bs : List Bool} {x : Row}

theorem West.head (p : West x (b::bs)) : x 0=b := by
  simpa [control,shove,pairs] using p 0

theorem West.start (p : West x []) : Lower x 0 0 := by
  intro i
  rw [Int.zero_sub,p,control]

theorem West.step (p : West x (b::bs)) (z : ¬hit x 0) :
    West (Rule30.step x) bs := by
  intro i
  rw [Rule30.step,show -↑i-(1:Int)= -↑(i+1:Nat) by omega,p,p,control]
  cases i with
  | zero =>
    have u := solves (control bs) b 0
    change localRule (shove _ _ 1) b (x 1)=_
    change localRule _ b false=_ at u
    rw [hit,p.head,Int.zero_add] at z
    cases b <;> cases e : x 1 <;> simp_all [localRule]

  | succ j =>
    rw [show -↑(j+1:Nat)+(1:Int)= -↑j by omega,p,control]
    exact solves _ _ _

private theorem aligned (p : Bool × Bool) (i : Nat) :
    pairs (ground 0) p (41+i) = field 0 i := by
  induction i with
  | zero =>
    have h : ∀ p : Bool × Bool, pairs (ground 0) p 41=field 12 41 := by
      rintro ⟨a,b⟩
      cases a <;> cases b <;> decide +kernel
    rw [Nat.add_zero,h,skew 12 0]
    rfl
  | succ i ih =>
    rw [←Nat.add_assoc,show 41+i+1=(41+i).succ by rfl,pairs,ih,
      show ground 0 (41+i)=ground (0+1) i by rw [ground,Nat.add_comm,skew];rfl,back]

theorem fixed (w : List Bool) (i : Nat) :
    control w (41*w.length+i)=ground 0 i := by
  induction w generalizing i with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add,control]
  | cons b w ih =>
    have h (j : Nat) : pairs (control w) (b,false) (41*w.length+j)=
        pairs (ground 0) (pairs (control w) (b,false) (41*w.length)) j := by
      induction j with
      | zero => rfl
      | succ j u => rw [←Nat.add_assoc,pairs,u,ih,pairs]
    rw [List.length_cons,control,shove,
      show 41*(w.length+1)+i=41*w.length+(41+i) by omega,h,aligned]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
