import Rule30.CompassQueueFlareDrainSource

/-!
Complete the actual cyclic tag computation after the first high head
at phase one. The generated queue takes two further rewrites and
a final pass over zeros to empty.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Pulse (Word)
open Relay (copies block)
set_option Elab.async false

def triples : Nat → Word
  | 0 => []
  | n+1 => [false,false,true]++triples n

def zeros (n : Nat) : Word := List.replicate n false

def Exhaust (w : Word) (t : Nat) :=
  CTS.halted (state w t) ∧ ∀ j<t,¬CTS.halted (state w j)

variable {m i j : Nat} {w : Word}

private theorem back (m : Nat) : triples m++[false,false,true]=triples (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [triples,List.append_assoc,ih];rfl

/-- Each 110 at phase one writes 001. -/
theorem firstPass (m : Nat) (w : Word) :
    iterateSource CTS.next (cfg 1 (true::(copies m++w))) (3*m)=
      cfg 1 (true::(w++triples m)) := by
  induction m generalizing w with
  | zero => simp [copies,triples,iterateSource]
  | succ m ih =>
    have one : iterateSource CTS.next (cfg 1 (true::(copies (m+1)++w))) 3=
        cfg 1 (true::(copies m++(w++[false,false,true]))) := by
      simp [cfg,copies,block,iterateSource,CTS.next,program,List.append_assoc]
    rw [show 3*(m+1)=3+3*m by omega,add,one,ih,List.append_assoc]
    rfl

/-- Each 001 at phase two writes just one zero. -/
theorem secondPass (m : Nat) (w : Word) :
    iterateSource CTS.next (cfg 2 (triples m++w)) (3*m)=cfg 2 (w++zeros m) := by
  induction m generalizing w with
  | zero => simp [zeros,triples,iterateSource]
  | succ m ih =>
    have one : iterateSource CTS.next (cfg 2 (triples (m+1)++w)) 3=
        cfg 2 (triples m++(w++[false])) := by
      simp [cfg,triples,iterateSource,CTS.next,program,List.append_assoc]
    rw [show 3*(m+1)=3+3*m by omega,add,one,ih,List.append_assoc,zeros,zeros,
      List.replicate_succ]
    rfl

theorem lastPass (m : Nat) (p : Fin 3) :
    (iterateSource CTS.next (cfg p (false::zeros m)) m).tape=[false] := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [iterateSource,zeros,List.replicate_succ]
    exact ih ⟨(p.val+1)%3,by omega⟩

theorem turning (h : i≤m) :
    state (input m i) (visit m i+3*m+1)=cfg 2 (triples m++[false]) := by
  have p := packet h
  have f := firstPass m []
  rw [List.append_nil,List.nil_append] at f
  rw [show visit m i+3*m+1=visit m i+(3*m+1) by omega,state,add,
    show iterateSource CTS.next _ _=_ from p,add,f]
  rfl

theorem discarded (h : i≤m) :
    state (input m i) (visit m i+6*m+1)=cfg 2 (false::zeros m) := by
  have p := turning h
  rw [show visit m i+6*m+1=visit m i+3*m+1+3*m by omega,state,add,
    show iterateSource CTS.next _ _=_ from p,secondPass]
  rfl

theorem last (h : i≤m) :
    (state (input m i) (finish m i-1)).tape=[false] := by
  have p := discarded h
  rw [show finish m i-1=visit m i+6*m+1+m by unfold finish;omega,state,add,
    show iterateSource CTS.next _ _=_ from p,lastPass]

theorem persists (h : CTS.halted (state w i)) (l : i≤j) : CTS.halted (state w j) := by
  have stable (s : CTS.Config program) (p : CTS.halted s) (n : Nat) :
      iterateSource CTS.next s n=s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a : CTS.next s=s := by rw [CTS.next,show s.tape=[] from p]
      rw [iterateSource,a,ih]
  rw [show j=i+(j-i) by omega,state,add]
  exact (stable _ h _).symm ▸ h

theorem exhaustion (h : i≤m) : Exhaust (input m i) (finish m i) := by
  have v := last h
  constructor
  · have r := show state (input m i) (finish m i)=CTS.next (state (input m i) (finish m i-1)) by
      rw [show finish m i=finish m i-1+1 by unfold finish;omega,state,add,
        show finish m i-1+1-1=finish m i-1 by omega]
      rfl
    rw [r,CTS.halted,CTS.next,v];rfl
  intro j l g
  have p := persists g (show j≤finish m i-1 by omega)
  rw [CTS.halted,v] at p
  contradiction

theorem exhausted (h : i≤m+1) :
    CTS.halted (state (input m i) j) ↔ i≤m ∧ finish m i≤j := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact iff_of_false (quiet _ _) (by omega)
  have e := exhaustion (show i≤m by omega)
  exact ⟨fun g => ⟨by omega,Nat.le_of_not_gt (fun z => e.2 _ z g)⟩,fun g => persists e.1 g.2⟩

theorem language (h : i≤m+1) :
    Halts CTS.next CTS.halted (CTS.initial program (input m i)) ↔ i≤m :=
  ⟨fun ⟨_,g⟩ => ((exhausted h).mp g).1,fun e => ⟨_,(exhaustion e).1⟩⟩

theorem distinct (m : Nat) {i j : Nat} (l : i<j) : finish m i<finish m j := by
  unfold finish visit slot;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
