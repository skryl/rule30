import Rule30.CompassQueueFlareFinalBitSource

/-!
Each late trial reads an actual generated singleton. The bit decides
between emptying in one command and repeating the six-command cycle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
set_option Elab.async false

def finish (d : Nat) := 6*rounds d+1

def emission (w : Word) (t : Nat) :=
  let s := state w t
  if s.tape.head?=some true then program.rules s.phase else []

def writes (w : Word) : Nat → Word
  | 0 => []
  | t+1 => writes w t++emission w t

def swapHead (s : CTS.Config program) : CTS.Config program :=
  match s.tape with
  | [] => s
  | b::v => ⟨s.phase,(!b)::v⟩

def Exhaust (w : Word) (n : Nat) :=
  CTS.halted (state w n) ∧ ∀ j<n,¬CTS.halted (state w j)

variable {d k j t : Nat} {w : Word}

theorem step (w : Word) (t : Nat) : state w (t+1)=CTS.next (state w t) := by
  rw [state,add];rfl

theorem accounting (w : Word) (t : Nat) :
    (state w t).tape=(w++writes w t).drop t := by
  induction t with
  | zero => simp [state,writes,iterateSource,start,CTS.initial]
  | succ t ih =>
    rw [step,writes,←List.append_assoc,emission,CTS.next]
    cases h : (state w t).tape with
    | nil =>
      have l := congrArg List.length ih
      rw [h,List.length_nil,List.length_drop] at l
      simp only [List.head?_nil,reduceCtorEq,if_false,List.append_nil]
      rw [h,List.drop_eq_nil_of_le (by omega)]
    | cons b v =>
      have z : t<(w++writes w t).length := by
        by_cases r : t<(w++writes w t).length
        · exact r
        rw [h,List.drop_eq_nil_of_le (by omega)] at ih;contradiction
      rw [List.drop_append_of_le_length (by omega),←List.drop_drop,←ih,h]
      cases b <;> simp

theorem generated (d : Nat) (b : Bool) :
    let w := input d b
    let n := 6*rounds d
    w.length<n ∧ trial w (rounds d)=start [b] ∧
    (writes w n).drop (n-w.length)=[b] := by
  have a := (reach d b).1
  have e : (input d b).length<6*rounds d := by rw [length];exact (growth d).2.2
  refine ⟨e,a,?_⟩
  have r := accounting (input d b) (6*rounds d)
  rw [List.drop_append_eq_append_drop,List.drop_eq_nil_of_le (Nat.le_of_lt e),List.nil_append] at r
  exact r.symm.trans (congrArg CTS.Config.tape a)

theorem absorbed {v : CTS.Config program} (e : CTS.halted v) (t : Nat) :
    iterateSource CTS.next v t=v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a : CTS.next v=v := by rw [CTS.next,show v.tape=[] from e]
    rw [iterateSource,a,ih]

theorem persists (h : CTS.halted (state w j)) (l : j≤t) : CTS.halted (state w t) := by
  rw [show t=j+(t-j) by omega,state,add]
  exact (absorbed h _).symm ▸ h

theorem returns (k : Nat) : trial [true] k=start [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trial,Nat.mul_succ,advance ih]
    rfl

theorem cycle :
    (state [true] 1).tape=[true,false] ∧
    (state [true] 2).tape=[false,true,true] ∧
    (state [true] 3).tape=[true,true] ∧
    (state [true] 4).tape=[true,false,true] ∧
    (state [true] 5).tape=[false,true] ∧ state [true] 6=start [true] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem live (l : rounds d≤k) : trial (input d true) k=start [true] := by
  rw [←Nat.add_sub_of_le l,(reach d true).after,returns]

theorem never (d t : Nat) : ¬CTS.halted (state (input d true) t) := by
  intro h
  have a := persists h (show t≤6*(rounds d+t) by omega)
  change CTS.halted (trial _ _) at a
  rw [live (by omega)] at a
  cases a

theorem exhaust (d : Nat) : Exhaust (input d false) (finish d) := by
  constructor
  · rw [finish,step,show state (input d false) (6*rounds d)=_ from (reach d false).1]
    rfl
  intro j l a
  have z := persists a (show j≤6*rounds d by unfold finish at l;omega)
  change CTS.halted (trial _ _) at z
  rw [(reach ..).1] at z
  cases z

theorem halted (d t : Nat) (b : Bool) :
    CTS.halted (state (input d b) t) ↔ b=false ∧ finish d≤t := by
  cases b with
  | true => exact iff_of_false (never d t) (by simp)
  | false => exact ⟨fun h => ⟨rfl,Nat.le_of_not_gt (fun u => (exhaust d).2 _ u h)⟩,
      fun h => persists (exhaust d).1 h.2⟩

theorem language (d : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (start (input d b)) ↔ b=false :=
  ⟨fun ⟨_,h⟩ => ((halted ..).mp h).1,fun e => ⟨finish d,(halted ..).mpr ⟨e,Nat.le_refl _⟩⟩⟩

theorem every (l : rounds d≤k) :
    let w := input d true
    (writes w (6*k)).drop (6*k-w.length)=[true] ∧
    trial w k=start [true] ∧
    CTS.halted (CTS.next (swapHead (trial w k))) := by
  have a := live l
  have e : (input d true).length≤6*k := by rw [length];have := growth d;omega
  refine ⟨?_,a,?_⟩
  · have r := accounting (input d true) (6*k)
    rw [List.drop_append_eq_append_drop,List.drop_eq_nil_of_le e,List.nil_append] at r
    exact r.symm.trans (congrArg CTS.Config.tape a)
  rw [a];rfl

theorem rescue (d t : Nat) :
    iterateSource CTS.next (swapHead (trial (input d false) (rounds d))) t=
    state (input d true) (6*rounds d+t) := by
  rw [(reach d false).1,advance (reach d true).1];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
