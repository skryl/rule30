import Rule30.CompassQueueFlareMillSource

/-!
All clocks start at phase zero. Every five commands the undisturbed
queue is restored literally. The block bits can be changed after an
arbitrary number of complete rotations, when their original copies
have already left the tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
set_option Elab.async false

variable {w : Word} {n i j k r t : Nat}

def Exhaust (w : Word) (t : Nat) :=
  CTS.halted (state w t) ∧ ∀ i<t,¬CTS.halted (state w i)

def index (i : Nat) := 4+5*i

def change (s : CTS.Config program) (i : Nat) : CTS.Config program :=
  ⟨s.phase,s.tape.set (index i) true⟩

def emitted (w : Word) (t : Nat) :=
  let q := state w t
  if q.tape.head?=some true then program.rules q.phase else []

def writes (w : Word) : Nat → Word
  | 0 => []
  | t+1 => writes w t++emitted w t

theorem step (w : Word) (t : Nat) : state w (t+1)=CTS.next (state w t) := by
  rw [state,add];rfl

theorem accounting (w : Word) (t : Nat) :
    (state w t).tape=(w++writes w t).drop t := by
  induction t with
  | zero => simp [state,start,iterateSource,writes,CTS.initial]
  | succ t ih =>
    rw [step,writes,←List.append_assoc,emitted,CTS.next]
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

theorem replaced (h : w.length≤t) :
    (writes w t).drop (t-w.length)=(state w t).tape := by
  rw [accounting,List.drop_append_eq_append_drop,List.drop_eq_nil_of_le h,List.nil_append]

theorem persists (h : CTS.halted (state w j)) (l : j≤t) : CTS.halted (state w t) := by
  induction l with
  | refl => exact h
  | @step t _ ih =>
    rw [step,CTS.next,show (state w t).tape=[] from ih]
    exact ih

theorem before (h : i≤n) (l : k<last n i) :
    (state (input n i) (trial k)).tape.head?=some true := by
  rw [←shift]
  exact (finalPass h).2 k l

theorem singleton (h : i≤n) :
    state (input n i) (trial (last n i))=⟨⟨3,by decide⟩,[false]⟩ := by
  rw [←shift,trial,show 5*last n i+3+1=5*last n i+4 by omega,(finalPass h).after]
  rfl

theorem generated (h : i≤n) :
    let w := input n i
    let t := trial (last n i)
    w.length<t ∧ (writes w t).drop (t-w.length)=[false] := by
  have l : (input n i).length<trial (last n i) := by rw [length];unfold trial last;omega
  refine ⟨l,?_⟩
  dsimp only;rw [replaced (Nat.le_of_lt l),singleton h]

theorem exhaustion (h : i≤n) : Exhaust (input n i) (finish n i) := by
  constructor
  · rw [finish,step,singleton h]
    rfl
  intro t l p
  have a := persists p (show t≤trial (last n i) by unfold finish at l;omega)
  rw [singleton h] at a
  cases a

theorem liveEq (n : Nat) : live n=suffix++copies (n+1) := by
  rw [live,input,queue,if_neg (by omega)]

theorem returns (n k : Nat) : state (live n) (5*k)=start (live n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,state,add,show iterateSource CTS.next _ _=_ from ih]
    have a := rotate 1 (copies (n+1))
    rw [show copies 1++copies (n+1)=false::live n by rw [liveEq];rfl,
      show copies (n+1)++copies 1=false::live n by
        rw [liveEq];unfold copies;rw [join];rfl] at a
    have b := a.after 1
    rw [shift] at b
    exact b.trans (shift _ 0)

theorem active (n k : Nat) : (state (live n) (trial k)).tape.head?=some true := by
  rw [trial,state,add,show iterateSource CTS.next _ _=_ from returns n k,liveEq]
  rfl

theorem quiet (n t : Nat) : ¬CTS.halted (state (live n) t) := by
  intro h
  have p := persists h (show t≤trial t by unfold trial;omega)
  have a := active n t
  rw [show (state _ _).tape=[] from p] at a
  contradiction

theorem halted (h : i≤n+1) :
    CTS.halted (state (input n i) t) ↔ i≤n ∧ finish n i≤t := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact iff_of_false (quiet _ _) (by omega)
  exact ⟨fun u => ⟨by omega,Nat.le_of_not_gt (fun r => (exhaustion (by omega : i≤n)).2 _ r u)⟩,
         fun u => persists (exhaustion u.1).1 u.2⟩

theorem language (h : i≤n+1) :
    Halts CTS.next CTS.halted (start (input n i)) ↔ i≤n :=
  ⟨fun ⟨_,u⟩ => ((halted h).mp u).1,fun l => ⟨_,(exhaustion l).1⟩⟩

theorem distinct (n : Nat) (h : i<j) : finish n i<finish n j := by
  unfold finish trial last; omega

private theorem setCopies (h : i≤n) :
    (copies (n+1)).set (5*i) true=copies i++changed++copies (n-i) := by
  induction i generalizing n with
  | zero => rw [Nat.sub_zero];rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub,show 5*(i+1)=5*i+1+1+1+1+1 by omega]
      change ordinary++(copies (n+1)).set (5*i) true=_
      rw [ih (by omega)]
      simp [copies,blocks,List.append_assoc]

theorem edited (h : i≤n) : (live n).set (index i) true=input n i := by
  rw [liveEq,input,queue,if_pos h,index,show 4+5*i=5*i+1+1+1+1 by omega]
  change suffix++(copies (n+1)).set (5*i) true=_
  rw [setCopies h]

theorem raw (h : i≤n) :
    (live n)[index i]?=some false := by
  have e : ∀ n i : Nat,i≤n → (copies (n+1))[5*i]?=some false := by
    intro m j l
    induction j generalizing m with
    | zero => rfl
    | succ j ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [show 5*(j+1)=5*j+1+1+1+1+1 by omega]
        exact ih _ (by omega)
  rw [liveEq,index,show 4+5*i=5*i+1+1+1+1 by omega]
  exact e n i h

theorem select (n i : Nat) (h : i≤n+1) (l : j≤n) :
    (input n i)[index j]?=some (decide (i=j)) := by
  rcases Nat.eq_or_lt_of_le h with rfl|u
  · rw [decide_eq_false (by omega : n+1≠j)];exact raw l
  rw [←edited (by omega : i≤n),List.getElem?_set]
  have z : index j<(live n).length := by rw [live,length];unfold index;omega
  by_cases b : i=j
  · subst i;simp [z]
  simp [show index i≠index j by unfold index;omega,raw l,b,z,
    show index j≠index i by unfold index;omega]

theorem restart (h : i≤n) (r t : Nat) :
    iterateSource CTS.next (change (state (live n) (5*r)) i) t=state (input n i) t := by
  rw [returns,change,start,CTS.initial]
  dsimp only
  rw [edited h];rfl

theorem refreshed (h : i≤n) (l : n+2≤r) :
    let w := live n
    let fresh := (writes w (5*r)).drop (5*r-w.length)
    fresh=w ∧ fresh[index i]?=some false ∧
    change (state w (5*r)) i=start (input n i) := by
  have e : (live n).length≤5*r := by rw [live,length];omega
  dsimp only
  rw [replaced e,returns]
  exact ⟨rfl,raw h,by rw [change,start,CTS.initial];dsimp only;rw [edited h];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
