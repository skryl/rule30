import Rule30.GridRevisitClockRailPass

/-!
The doubly infinite idle field never rings. A semi-infinite idle
suffix is also silent until an actual disturbance could reach it.
-/
namespace Rule30.Grid.Revisit.ClockRail
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1600

def idle (t : Nat) : Tape := fun r => (slab t).testBit (r%713)
def blank : Row := fun i => idle 0 ((-i)%713).toNat

def detector : Detector where
  start := -556
  pattern := List.ofFn fun j : Fin 557 => face (556-j.val)
  nonempty := by
    intro h
    have a := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at a
    omega

theorem fires (y : Row) : detector.fires y ↔ ∀u : Nat,u<557 → y (-↑u)=face u := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h u l
    have a := h ⟨556-u,by rw [List.length_ofFn];omega⟩
    dsimp only at a
    rwa [show (-556:Int)+↑(556-u:Nat)= -↑u by omega,show 556-(556-u)=u by omega] at a
  intro h v
  have e : v.val<557 := by exact Nat.lt_of_lt_of_eq v.isLt List.length_ofFn
  rw [show (-556:Int)+↑v.val= -↑(556-v.val:Nat) by omega]
  exact h _ (by omega)

theorem cycle : ∀t : Fin 15, ((twice (t.val+1) >>> 2)%2^713)=
    (((twice t.val >>> 2) ^^^ ((twice t.val >>> 1) ||| twice t.val))%2^713) := by
  decide +kernel

theorem next (t r : Nat) :
    idle (t+1) (r+2)=(idle t (r+2) ^^ (idle t (r+1) || idle t r)) := by
  have a := congrArg (fun v : Nat=> v.testBit (r%713)) (cycle ⟨t%15,by omega⟩)
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true (by omega : r%713<713),
    Bool.true_and,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,twice_read _ _ (by omega),
    twice_read _ _ (by omega),twice_read _ _ (by omega),twice_read _ _ (by omega),phase,
    ←phase (t%15+1),show (t%15+1)%15=(t+1)%15 by omega,phase,
    show (2+r%713)%713=(r+2)%713 by omega,show (1+r%713)%713=(r+1)%713 by omega,
    Nat.mod_mod] at a
  exact a

theorem blank_run (t : Nat) (i : Int) : run blank t i=idle t ((↑t-i)%713).toNat := by
  induction t generalizing i with
  | zero => rw [Int.natCast_zero,Int.zero_sub];rfl
  | succ t ih =>
    let r := ((↑t-(i+1))%713).toNat
    have a := next t r
    rw [Rule30.run,step,localRule,ih,ih,ih]
    unfold idle at *
    rw [show ((t+1:Nat)-(i:Int))%713=(↑t-(i-1))%713 by omega,
      show ((↑t-(i-1))%713).toNat%713=(r+2)%713 by unfold r;omega,
      show ((↑t-i)%713).toNat%713=(r+1)%713 by unfold r;omega]
    exact a.symm

theorem silent (t : Nat) : ¬detector.fires (run blank t) := by
  rw [fires]
  intro h
  apply miss (t:=t) (r:=t)
  intro u l
  have a := h u l
  rw [blank_run,idle,show ((↑t- -↑u:Int)%713).toNat%713=(t+u)%713 by omega] at a
  exact a

variable {x : Tape} {n p : Nat}

theorem remains (h : drop x n=idle p) (t i : Nat) (l : n+2*t≤i) :
    steps x t i=idle (p+t) (i-n) := by
  induction t generalizing i with
  | zero =>
    have a := congrFun h (i-n)
    rw [drop,Nat.add_sub_of_le (by omega)] at a
    exact a
  | succ t ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show r+2-n=r-n+2 by omega,show r+1-n=r-n+1 by omega]
    exact (next (p+t) (r-n)).symm

theorem quiet (h : drop x n=idle p) (t r : Nat) (l : n+2*t≤r) :
    ¬Mark (steps x t) r := by
  intro e
  apply miss (t:=p+t) (r:=r-n)
  intro u q
  have a := e u q
  rw [remains h _ _ (by omega),show r+u-n=r-n+u by omega] at a
  exact a

end Rule30.Grid.Revisit.ClockRail
