import Rule30.ForwardLoomOrchardPath

/-! Exact command counts for the transient, repeated contractions
and extinction. The surviving companion returns to the same complete
source state after 3 + 6n commands. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon.Source (State cfg atStep add stopped)

theorem takeSweep {p : Nat} {a b : String} {m : Nat} {s : State}
    (u v : Nat) (h : sweep (segment p a b m)=s) (r t : Nat)
    (x : (bits a).length=u) (y : (bits b).length=v) (e : u+v*m+r=t) :
    atStep (segment p a b m) t=atStep s r := by
  have l : (segment p a b m).tape.length=u+v*m := by
    change (bits a++copies (bits b) m).length=_
    rw [List.length_append,size,x,y]
  rw [←e,←l,add,←h]
  rfl

theorem transient (n : Nat) : atStep (high (27*n)) (7+921*n)=core n := by
  rw [high,takeSweep 3 9 (drain0 _) (4+678*n) _ rfl rfl (by omega),
    takeSweep 2 9 (drain1 _) (2+435*n) _ rfl rfl (by omega),
    show 27*n=3*(9*n) by omega,
    takeSweep 1 5 (drain2 _) (1+300*n) _ rfl rfl (by omega),
    takeSweep 1 12 (drain3 _) (192*n) _ rfl rfl (by omega),
    takeSweep 0 9 (drain4 _) (111*n) _ rfl rfl (by omega),
    show 9*n=3*(3*n) by omega,
    takeSweep 0 4 (drain5 _) (75*n) _ rfl rfl (by omega),
    takeSweep 0 12 (drain6 _) (39*n) _ rfl rfl (by omega),
    takeSweep 0 9 (drain7 _) (12*n) _ rfl rfl (by omega),
    takeSweep 0 4 (drain8 _) 0 _ rfl rfl (by omega)]
  rfl

theorem pair (n : Nat) : atStep (core (3*n)) (57*n)=core n := by
  rw [core,takeSweep 0 12 (drain9 _) (21*n) _ rfl rfl (by omega),
    takeSweep 0 7 (drain10 _) 0 _ rfl rfl (by omega)]
  rfl

theorem backward (d : Nat) : atStep (core (2*3^d)) (57*(3^d-1))=core 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : 0<3^d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show 2*(3^d*3)=3*(2*3^d) by omega,
      show 57*(3^d*3-1)=57*(2*3^d)+57*(3^d-1) by omega,add,pair,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem tail : (atStep (core 2) 59).tape=[false] ∧ (atStep (core 2) 60).tape=[] := by
  decide +kernel

theorem expires (d : Nat) :
    let s := high (repeats d)
    let t := 1899*3^d+10
    CTS.halted (atStep s t) ∧ ∀i<t,¬CTS.halted (atStep s i) := by
  dsimp only
  have v : 0<3^d := Nat.pow_pos (by decide)
  have h : atStep (high (repeats d)) (1899*3^d+10-60)=core 2 := by
    rw [repeats,show 54*3^d=27*(2*3^d) by omega,
      show 1899*3^d+10-60=7+921*(2*3^d)+57*(3^d-1) by omega,
      add,transient,backward]
  constructor
  · rw [show 1899*3^d+10=(1899*3^d+10-60)+60 by omega,add,h]
    exact tail.2
  intro i l z
  have q := stopped z (1899*3^d+10-1-i)
  rw [←add,show i+(1899*3^d+10-1-i)=(1899*3^d+10-60)+59 by omega,add,h,
    CTS.halted,tail.1] at q
  contradiction

theorem returns (n : Nat) : atStep (even n) (3+6*n)=even n := by
  rw [even,takeSweep 2 3 (live3 _) (1+3*n) _ rfl rfl (by omega),
    takeSweep 1 3 (live4 _) 0 _ rfl rfl (by omega)]
  rfl

end Rule30.ForwardLoom.Orchard
