import Rule30.TwoExpandSignalState

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Key
variable {m : Nat}

theorem stamp (p : Program m) (c : State m) (k t : Nat) :
    Hit (code p c k) true t ↔ t=date (Two.step p c) (k+spent p c) := by
  rw [code,report _ _ (show 0<magnitude c k from positive _ _ _),encoded]

def returnTime (p : Program m) (c : State m) (k : Nat) :=
  177*179*lastSlot c.pc (magnitude c k) (p c.pc)+356

theorem handoff (p : Program m) (c : State m) (k : Nat) (r : Scripted)
    (h : Live x 0 true (preload (code p c k++(.hold::r)))) :
    Live (run x (returnTime p c k)) 0 (short (magnitude c k) (p c.pc)) (preload r) ∧
    label c.pc (run x (returnTime p c k) 1) (p c.pc)=(Two.step p c).pc ∧
    ∀ t, t<returnTime p c k → (alarm.fires (run x t) ↔ t=date (Two.step p c) (k+spent p c)) := by
  have l : 0<magnitude c k := positive _ _ _
  have e : returnTime p c k=elapsed (code p c k)+179 := by
    rw [returnTime,code,size _ _ l]
  rw [e]
  have u := reuse _ _ h
  have a : result (code p c k) true=short (magnitude c k) (p c.pc) := choice _ _ l
  rw [a] at u
  refine ⟨u,?_,?_⟩
  · rw [show run x (elapsed (code p c k)+179) 1=_ from u.read,←exit p c k]
    cases p c.pc <;> rfl
  intro t g
  rw [carry _ _ t g h,stamp]

def field (n : Nat) (w : List Bool) := List.replicate n false ++ true::w

def take : List Bool → Nat × List Bool
  | [] => (0,[])
  | true::w => (0,w)
  | false::w => let (n,r) := take w; (n+1,r)

theorem field_ok (n : Nat) (w : List Bool) : take (field n w)=(n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show field (n+1) w=false::field n w by simp [field,List.replicate_succ],take,ih]

def input (c : State m) (k : Nat) :=
  field c.pc.val (field c.x (field c.y (List.replicate k true)))

def parse (m : Nat) (w : List Bool) : State (m+1) × Nat :=
  let (q,r) := take w
  let (x,s) := take r
  let (y,t) := take s
  (⟨⟨q%(m+1),Nat.mod_lt _ (by omega)⟩,x,y⟩,t.length)

theorem parse_ok (c : State (m+1)) (k : Nat) :
    parse m (input c k)=(c,k) := by
  simp [input,parse,field_ok,Nat.mod_eq_of_lt c.pc.isLt]

def installer (p : Program (m+1)) :=
  encoding fun w => let (c,k) := parse m w; code p c k

theorem installed (p : Program (m+1)) (c : State (m+1)) (k t : Nat) :
    alarm.fires (run ((installer p).row (input c k)) t) ↔
      t=date (Two.step p c) (k+spent p c) := by
  rw [installer,physical,parse_ok]
  exact (trace _ (prepared _) t).trans (stamp p c k t)

theorem unique (p : Program (m+1)) (c d : State (m+1)) (k j : Nat) :
    alarm.fires (run ((installer p).row (input c k)) (date d j)) ↔
      d=Two.step p c ∧ j=k+spent p c := by
  rw [installed]
  exact ⟨inject,by rintro ⟨rfl,rfl⟩;rfl⟩

end Key

end Rule30.Two.Expand.Signal
