import Rule30.ForwardLoomBobbinGearRead

/-! Trace the high B command's own appendant into the gate.
The child at index one of X reaches AND for high A and OR for low A. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word line table tick)

def route (a : Bool) : Gate := if a then 1 else 7

def delivers (x : Word) (s t : Nat) :=
  ∃v y z : Word,
    line source x s=true::(v++y) ∧ line source x (s+1)=v++y++X ∧
    line source x (s+1+v.length)=y++X++z ∧
    t=s+1+v.length+y.length+1 ∧ field x t=some true

theorem track {x u v y : Word} {s : Nat}
    (h : line source x s=u++true::v) (f : Part (phase s) u 2 y) :
    delivers x (s+u.length) (s+(u++true::v).length+(y.length+1)) := by
  obtain ⟨p,e⟩ := f.after rfl h
  have a : line source x (s+u.length+1)=v++y++X := by
    have b : table source (s+u.length)=X := by
      change birth (phase _)=X
      rw [p]
      rfl
    rw [tick,b,e]
    rfl
  have b : line source x (s+u.length+1)=v++(y++X) := by rwa [←List.append_assoc]
  have c := sweep b
  have d : s+(u++true::v).length+(y.length+1)=s+u.length+1+v.length+y.length+1 := by
    rw [List.length_append,List.length_cons];omega
  refine ⟨v,y,_,e,a,c,d,?_⟩
  rw [d]
  have g := sweep (t:=s+u.length+1+v.length) (w:=x) (x:=y++[false])
    (y:=true::([false,false,false]++children (scan (phase (s+u.length+1)) v).ones))
    (by rw [c,List.append_assoc,List.append_assoc];rfl)
  rw [List.length_append,show [false].length=1 by rfl,←Nat.add_assoc] at g
  rw [field,g];rfl

theorem path (l : File) (a gap : Bool) :
    Part 0 (body 0 gap l++lead 0 a++leftPin a) 2 (body 1 false l++lead 1 a) := by
  have v : Part (phi (port 0 a)) (leftPin a) 2 [] := by
    cases a <;> constructor <;> rfl
  have h := ((bodyStep 0 gap l).join (leadStep 0 a)).join v
  rw [List.append_nil] at h
  exact h

theorem preSize (l : File) (a gap : Bool) :
    (body 0 gap l++lead 0 a++leftPin a).length=budget gap l+5147 := by
  rw [List.length_append,List.length_append,bodySize,Nat.add_assoc,before]

theorem childSize (l : File) (a : Bool) :
    (body 1 false l++lead 1 a).length+1=work l+site (route a) := by
  rw [List.length_append,bodySize,headLength,Nat.add_assoc]
  cases a <;> rfl

theorem write {x : Word} {s : Nat} (l r : File) (a spare gap : Bool)
    (p : phase s=0)
    (h : line source x s=body 0 gap (l++⟨a,true,spare⟩::r)++trailer 0) :
    delivers x (s+(budget gap l+5147))
      (s+(budget gap (l++⟨a,true,spare⟩::r)+7659)+(work l+site (route a))) := by
  let v := rightPin a ++ tail 0 a ++ slot 0 gap spare ++ (body 0 gap r++trailer 0)
  have f : slot (port 0 a) gap true=leftPin a++true::rightPin a := by cases a <;> rfl
  have g : line source x s=(body 0 gap l++lead 0 a++leftPin a)++true::v := by
    rw [h,layout]
    simp only [frame,f,List.append_assoc,List.cons_append,v]
  have k := track g (y:=body 1 false l++lead 1 a) (by rw [p];exact path l a gap)
  rw [←g,h,preSize,childSize,List.length_append,trailerSize,bodySize] at k
  exact k


theorem onStart (l r : File) (a spare : Bool) :
    let w := l++⟨a,true,spare⟩::r
    delivers (seed w) (15365*l.length+5147) (start w+(work l+site (route a))) := by
  let w := l++⟨a,true,spare⟩::r
  have h := write (x:=seed w) (s:=0) l r a spare true rfl rfl
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h

theorem again (l r : File) (a spare : Bool) (k : Nat) :
    let w := l++⟨a,true,spare⟩::r
    let t := start w+period w*k+3*work w+22971
    delivers (seed w) (t+(work l+5147)) (t+(work w+7659)+(work l+site (route a))) := by
  let w := l++⟨a,true,spare⟩::r
  have h := home (runs w k)
  exact write l r a spare false h.1 h.2

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
