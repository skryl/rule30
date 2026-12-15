import Rule30.ForwardLoomDrumSwitch

/-!
The last Turn before any chosen suffix sees a zero pulse on its
first ray. Its time and location depend on the processed prefix
and remaining length. No future payload bit enters this choice.
-/
namespace Rule30.ForwardLoom.Drum.Relay
open Weave Weave.Block HiddenTile
open Ruler (frame)
open Source (Tape line train_add tokenTime rawTime)

def suffix (v : Tape) := train v++[erase]
def cue (u v : Tape) := tokenTime true (u++v).length u-980
def ray (u v : Tape) := gate (u++v).length+↑(width (suffix v))+1242
def site (u v : Tape) := ray u v+↑(cue u v)
def target (u v : Tape) := u++v.map Bool.not

theorem count_add (b : Bool) (u v : Tape) :
    count b (u++v)=count b u+count b v := by
  induction u with
  | nil => simp [count]
  | cons c u ih => rw [List.cons_append,count,ih,count,Nat.add_assoc]

theorem count_opposite (b : Bool) (v : Tape) :
    count b (v.map Bool.not)=count (!b) v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [List.map_cons,count,ih,count]
    have e : hit b (!c)=hit (!b) c := by cases b <;> cases c <;> decide
    rw [e]

theorem size_target (u v : Tape) : (target u v).length=(u++v).length := by
  simp [target]

theorem words (u : Tape) : ∃ bs, lead++train u=bs++[turn] := by
  cases h : u.reverse with
  | nil =>
    have z : u=[] := by simpa using congrArg List.reverse h
    subst u; exact ⟨[turn,weigh],rfl⟩
  | cons c w =>
    have z : u=w.reverse++[c] := by simpa using congrArg List.reverse h
    rw [z,train_add,←List.append_assoc]
    refine ⟨(lead++train w.reverse)++(train [c]).dropLast,?_⟩
    simp only [List.append_assoc]
    cases c <;> rfl

theorem parts (v : Tape) :
    width (suffix v)=34965*v.length+1293 ∧ offset (suffix v)=819*v.length+22 ∧
    state (suffix v) false=false ∧
    time (suffix v) false=26721*v.length+306*count false v+998 := by
  obtain ⟨a,b,c,d⟩ := train_eq false v
  rw [suffix,width_add,offset_add,state_add,time_add,a,b,c,d]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem dates (u v : Tape) :
    cue u v<stage true (u++v) ∧
    cue u v+954+time (suffix v) false=stage true (target u v) ∧
    (13+offset (track (u++v))+cue u v)%34=(34+offset (suffix v))%34 := by
  have c := (train_eq true u).2.2.2
  have d := (parts v).2.2.2
  have a := (parts v).2.1
  have g := (table true (u++v)).2.1
  unfold cue tokenTime rawTime stage
  rw [size_target,target,count_add,count_add,count_opposite,show (!true)=false by rfl,List.length_append,
    show time lead true=3003 by rfl,show latency true=219 by rfl]
  rw [List.length_append] at g
  omega

theorem independent (u v w : Tape) (e : v.length=w.length) :
    cue u v=cue u w ∧ site u v=site u w := by
  simp only [cue,site,ray,List.length_append,e,(parts v).1,(parts w).1,and_self]

theorem active (u v : Tape) :
    Hot (frame (line true (u++v)) (cue u v)) (ray u v) false (turn::suffix v) := by
  obtain ⟨bs,h⟩ := words u
  have p := Source.raw_front true (u++v)
  rw [main,train_add,←List.append_assoc,←List.append_assoc,h,List.append_assoc,List.append_assoc] at p
  have s := p.cross
  have a := congrArg width h
  have b := congrArg (fun cs => state cs true) h
  have d := congrArg (fun cs => time cs true) h
  dsimp only at b d
  obtain ⟨r,_,z,_⟩ := initial true
  obtain ⟨i,_,l,_⟩ := train_eq true u
  rw [width_add,width_add,r,i,show width [turn]=1242 by rfl] at a
  rw [state_add,state_add,z,l] at b
  have k : state bs true=false := by
    cases f : state bs true
    · rfl
    rw [f] at b
    cases b
  rw [time_add,time_add,z,k,show time [turn] false=980 by rfl] at d
  rw [k,←Ruler.add,show rawTime true (u++v).length+time bs true=cue u v
    by unfold cue tokenTime;omega,
    show edge (u++v).length-4968*↑(u++v).length-↑(width bs)=ray u v
      by unfold edge ray gate;rw [(parts v).1,List.length_append];omega] at s
  exact s

theorem first_bit (u v : Tape) :
    run (line true (u++v)) (cue u v) (site u v)=false ∧
    (pair (phase false)).testBit 0=true := by
  have g := (active u v).2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at g
  exact ⟨g.trans (live false).1,(live false).2⟩

end Rule30.ForwardLoom.Drum.Relay
