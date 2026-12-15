import Rule30.ForwardLoomBeaconSource

/-! After three sweeps both branches return to slot one at
the same source ordinal. The tapes there are empty and a lone
one respectively. The latter enters a three-step productive loop. -/
namespace Rule30.ForwardLoom.Beacon.Source
open Rotor.Front.Pair.Compass.Pulse (Word)

def endState (v : Bool) := cfg 1 (if v then [] else [true])
def steps (xs : List Job) (k : Nat) := 3*xs.length+4+12*k

theorem drop (p k : Nat) (w : Word) :
    atStep (cfg p (zeros (3*k)++w)) (3*k)=cfg p w := by
  induction k with
  | zero => simp [zeros];rfl
  | succ k ih =>
    have h (r : Word) : atStep (cfg p (false::false::false::r)) 3=cfg p r := by
      have a : cfg p (false::false::false::r)=cfg (p%3) (false::false::false::r) := by
        simp [cfg]
      have b : cfg p r=cfg (p%3) r := by simp [cfg]
      rw [a,b]
      obtain e|e|e : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
      all_goals rw [e];simp [atStep,iterateSource,CTS.next,cfg,program]
    rw [show 3*(k+1)=3+3*k by omega,add,show
      zeros (3+3*k)++w=false::false::false::(zeros (3*k)++w) by
        rw [Nat.add_comm 3 (3*k)];rfl,h,ih]

theorem third (v : Bool) (k : Nat) :
    atStep (cfg 2 (frontTape v++zeros (3*k))) (2+3*k)=endState v := by
  cases v with
  | false =>
    have a : atStep (cfg 2 (frontTape false++zeros (3*k))) 2=cfg 1 (zeros (3*k)++[true]) := by
      simp [atStep,iterateSource,CTS.next,cfg,program,frontTape]
    rw [add,a,drop];rfl
  | true =>
    have a : atStep (cfg 2 (frontTape true++zeros (3*k))) 1=cfg 0 (zeros (3*k)++[false]) := by
      simp [atStep,iterateSource,CTS.next,cfg,program,frontTape]
    rw [show 2+3*k=1+3*k+1 by omega,add,add,a,drop];rfl

variable {v : Bool} {k : Nat} {xs : List Job}

theorem complete (h : writes xs=output v k) :
    atStep (CTS.initial program (tape xs)) (steps xs k)=endState v := by
  rw [show steps xs k=3*xs.length+(2+9*k)+(2+3*k) by unfold steps;omega,add,add _ (3*xs.length) (2+9*k),
    generated,h,second,third]

theorem repeated (k : Nat) : atStep (endState false) (3*k)=endState false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 3*(k+1)=3*k+3 by omega,add,ih];rfl

theorem ongoing (t : Nat) :
    ¬CTS.halted (atStep (endState false) t) ∧
    (atStep (endState false) (3*t)).tape=[true] ∧
    (atStep (endState false) (3*t+1)).tape=[false,true] := by
  refine ⟨?_,by rw [repeated];rfl,by rw [add,repeated];rfl⟩
  have q : t=3*(t/3)+t%3 := by omega
  rw [q,add,repeated]
  obtain e|e|e : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  all_goals rw [e];unfold CTS.halted;decide

theorem stopped {s : State} (h : CTS.halted s) (i : Nat) : CTS.halted (atStep s i) := by
  have u : CTS.next s=s := by
    cases s with
    | mk p w =>
      change w=[] at h
      rw [h];rfl
  induction i with
  | zero => exact h
  | succ i ih => rw [atStep,iterateSource,u];exact ih

theorem survives (h : writes xs=output false k) (i : Nat) :
    ¬CTS.halted (atStep (CTS.initial program (tape xs)) i) := by
  intro z
  have q := stopped z (steps xs k)
  rw [←add,Nat.add_comm,add,complete h] at q
  exact (ongoing i).1 q

theorem decides (h : writes xs=output v k) :
    Halts CTS.next CTS.halted (CTS.initial program (tape xs)) ↔ v=true := by
  cases v with
  | false => exact iff_of_false (fun ⟨i,z⟩ => survives h i z) (by decide)
  | true => exact iff_of_true ⟨steps xs k,by change CTS.halted (atStep (CTS.initial program (tape xs)) (steps xs k));rw [complete h];rfl⟩ rfl

theorem lastZero (h : writes xs=output true k) :
    atStep (CTS.initial program (tape xs)) (steps xs k-1)=cfg 0 [false] := by
  have q : atStep (cfg 2 (frontTape true++zeros (3*k))) 1=cfg 0 (zeros (3*k)++[false]) := by
    simp [atStep,iterateSource,CTS.next,cfg,program,frontTape]
  rw [show steps xs k-1=3*xs.length+(2+9*k)+(1+3*k) by unfold steps;omega,
    add,add _ (3*xs.length) (2+9*k),generated,h,second,add,q,drop]

theorem firstHalt (h : writes xs=output true k) :
    let s := CTS.initial program (tape xs)
    CTS.halted (atStep s (steps xs k)) ∧ ∀i<steps xs k,¬CTS.halted (atStep s i) := by
  refine ⟨by rw [complete h];rfl,?_⟩
  intro i l z
  have q := stopped z (steps xs k-1-i)
  rw [←add,show i+(steps xs k-1-i)=steps xs k-1 by omega,lastZero h] at q
  contradiction

theorem productive (h : writes xs=output false k) (i : Nat) :
    let s := CTS.initial program (tape xs)
    (atStep s (steps xs k+3*i)).tape=[true] ∧
    (atStep s (steps xs k+3*i+1)).tape=[false,true] := by
  dsimp only
  rw [add _ (steps xs k) (3*i),complete h,repeated,
    add _ (steps xs k+3*i) 1,add _ (steps xs k) (3*i),complete h,repeated]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Beacon.Source
