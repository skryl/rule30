import Rule30.CompassBellApertureSevenSoundPortSpoolRun

/-! Read every emitted pair in the physical row. On the shorter
input, all these writes and only these writes are present after the
last original bit is consumed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool

def printed (r : Nat) (a : Bool) (j : Nat) :=
  let d := scan r a j
  output (run (seed r a) d.t) d.b

def history (r : Nat) (a : Bool) : Nat → List Bool
  | 0 => []
  | j+1 => history r a j ++ printed r a j

def issued (c : CTS.Config program) :=
  if c.tape.headD false then program.rules c.phase else []

variable {r i : Nat} {a : Bool}

theorem printedAt (h : ok r a) (j : Nat) : printed r a j=issued (source r a j) :=
  (follow (seed r a) ⟨235,0⟩ (initial r a h) j).correct.write

theorem ordinaryPrint (h : ok r a) (l : i<limit r a) :
    printed r a (4*i)=[true,false] ∧ printed r a (4*i+1)=[] ∧
    printed r a (4*i+2)=[] ∧ printed r a (4*i+3)=[] := by
  obtain ⟨u,v,w,z⟩ := firstFour h l
  simp only [printedAt h,u,v,w,z]
  rw [show limit r a-i=limit r a-i-1+1 by omega]
  generalize limit r a-i-1=k
  cases a <;> simp only [issued,state,tape,show 2*(k+1)=2*k+1+1 by omega,
    stack,List.cons_append,List.headD] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem soFar (h : ok r a) (l : i≤limit r a) : history r a (4*i)=stack i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨u,v,w,z⟩ := ordinaryPrint h (i:=i) (by omega)
    rw [show 4*(i+1)=4*i+3+1 by omega,history,history,history,history,ih (by omega),
      z,w,v,u,List.append_nil,List.append_nil,List.append_nil,stackMore]

theorem repeatedPrint (r : Nat) (g : 0<r) (j : Nat) :
    let t := 4*(r+j)
    printed r true t=[] ∧ printed r true (t+1)=[true,false] ∧
    printed r true (t+2)=[] ∧ printed r true (t+3)=[true,false] := by
  have v := (forever r g j).2.1
  cases r
  · omega
  simp only [printedAt (a:=true) (.inl g)]
  rw [nextSource,nextSource _ _ (4*(_+j)+1),nextSource _ _ (4*(_+j)+2),
    nextSource,nextSource _ _ (4*(_+j)+1),nextSource,v,liveA,liveB,liveC]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem ongoing (r : Nat) (g : 0<r) (j : Nat) :
    history r true (4*(r+j))=stack (r+2*j) := by
  induction j with
  | zero => exact soFar (.inl g) (by simp [limit])
  | succ j ih =>
    obtain ⟨u,v,w,z⟩ := repeatedPrint r g j
    rw [show 4*(r+(j+1))=4*(r+j)+3+1 by omega,history,history,history,history,ih,
      z,w,v,u,List.append_nil,List.append_nil,stackMore,stackMore,
      show r+2*j+1+1=r+2*(j+1) by omega]

theorem generated (r : Nat) (g : 0<r) :
    history r false (4*r)=stack r ∧ history r true (4*r)=stack r ∧
    (source r false (4*r)).tape=history r false (4*r) ∧
    (source r true (4*r)).tape=false::history r true (4*r) ∧
    (source r true (4*r+1)).tape=history r true (4*r) ∧
    printed r false (4*r)=[true,false] ∧ printed r true (4*r)=[] ∧
    printed r true (4*r+1)=[true,false] := by
  have a : r<limit r false := by simp [limit];omega
  have h := soFar (r:=r) (a:=false) (.inl g) (Nat.le_of_lt a)
  have l := soFar (r:=r) (a:=true) (.inl g) (i:=r) (by simp [limit])
  have e := (atLap r false (.inl g) r (by omega)).2.1
  have f := (atLap r true (.inl g) r (by simp [limit])).2.1
  have z := repeatedPrint r g 0
  rw [show limit r false-r=r by simp [limit];omega] at e
  rw [show limit r true-r=0 by simp [limit]] at f
  refine ⟨h,l,?_,?_,?_,(ordinaryPrint (.inl g) a).1,z.1,z.2.1⟩
  · rw [e,h];rfl
  · rw [f,l];rfl
  rw [nextSource,f,l,liveA];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
