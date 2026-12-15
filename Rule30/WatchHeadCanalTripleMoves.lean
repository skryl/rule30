import Rule30.WatchHeadCanalTripleSource

/-! The two histories at the last original command share every
previous strobe time, including the middle appending command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple

def costA (h : Nat) (a : Bool) := if a then 1+512*(6+8*weight h) else 3
def costB (h : Nat) (b : Bool) := if b then 8+512*weight h else 24
def age (h : Nat) (b : Bool) := 3+costB h b
def costC (h : Nat) (b c : Bool) :=
  if c then 64+2^(9+3*(out h b).length)*(6+8*weight h) else 192

variable (h n : Nat) (a b c : Bool)

set_option maxRecDepth 3500 in
theorem priceA : cost (prog h) 0 a [b,c]=costA h a := by
  cases a
  · simp [costA,cost,production,body,skip]
  rw [cost,show production (prog h) 0 true=high h by simp [production,prog,phase]]
  rfl
theorem priceB : cost (prog h) 3 b [c]=costB h b := by
  cases b
  · simp [costB,cost,production,body,skip]
  rw [cost,show production (prog h) 3 true=zeros h by simp [production,prog,phase]]
  rfl
theorem priceC : cost (prog h) 6 c (out h b)=costC h b c := by
  cases c
  · simp [costC,cost,production,body,skip]
  rw [cost,show production (prog h) 6 true=high h by simp [production,prog,phase]]
  rfl

theorem commandA :
    let x := sender n a b c
    (x.Mark 2 0 (x.row 0) ↔ a=true) ∧
    ∀ d, x.RawMove (Fast.shape (prog h)) (x.row 0) d ↔ d=costA h a := by
  intro x
  refine ⟨(x.mark (p:=goal h) (x.start (w:=tape a b c) rfl)).symm.trans ?_,?_⟩
  · simp [Plan.Target.marked,goal,CTS.initial,tape]
  intro d
  rw [x.rawMove (header n h a b c) (n:=0) (j:=0) (b:=a) (w:=[b,c]) rfl,priceA]

theorem markedMiddle :
    let x := sender n false b c
    x.RawMove (Fast.shape (prog h)) (x.row 0) 3 ∧
    x.State (middle h b c) 3 ∧ ¬x.Mark 2 0 (x.row 3) ∧
    (∀ d, x.RawMove (Fast.shape (prog h)) (x.row 3) d ↔ d=costB h b) ∧
    x.E+age h b=launch 6 (c::out h b) := by
  intro x
  have e : x.E+3=launch 3 [b,c] := by
    change launch 0 (tape false b c)+3=_
    cases b <;> cases c <;> decide +kernel
  have f : x.State (middle h b c) 3 := ⟨3,rfl,e⟩
  refine ⟨((commandA h n false b c).2 3).mpr rfl,f,
    mt (x.mark (p:=goal h) f).mpr (before h b c).2.2.2.1,?_,?_⟩
  · intro d
    rw [x.rawMove (header n h false b c) e,priceB]
  rw [age,←Nat.add_assoc,e,←priceB h b c,(Queue.crossed _ _ _ _).2]
  cases b <;> rfl

theorem commandC :
    let x := sender n false b c
    x.RawMove (Fast.shape (prog h)) (x.row 3) (costB h b) ∧
    x.State (last h b c) (age h b) ∧
    (x.Mark 2 0 (x.row (age h b)) ↔ c=true) ∧
    (∀ d, x.RawMove (Fast.shape (prog h)) (x.row (age h b)) d ↔ d=costC h b c) := by
  intro x
  have q := markedMiddle h n b c
  have e := q.2.2.2.2
  have f : x.State (last h b c) (age h b) := ⟨6,by apply Fin.ext;change (0:Nat)=6/3%2;decide,e⟩
  refine ⟨(q.2.2.2.1 _).mpr rfl,f,
    (x.mark (p:=goal h) f).symm.trans (before h b c).2.2.2.2,?_⟩
  intro d
  rw [x.rawMove (header n h false b c) e,priceC]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Triple
