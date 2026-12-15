import Rule30.ForwardLoomForgeRaw
import Rule30.ForwardLoomForgeSound

/-! In the first lane, change the newly written first digit.
In the other lane, change the single inverted copy of the live second
digit eight ticks after emission. Both diagnostics reconnect to an
exact compatible strip. Ordinary runs never perform either edit. -/
namespace Rule30.ForwardLoom.Forge

def check (i : Nat) := period*i + if slot i then 9 else 17
def wire (w : Word) (i : Nat) := port (-↑w.length) - if slot i then 0 else 50
def cut (w : Word) (i : Nat) := set (run (board w) (check i)) (wire w i) (!slot i)
def cold (i : Nat) : Block := if slot i then 4 else 5

variable {w : Word} {i : Nat} (g : Target w i)
include g

theorem qualified : line w (↑i- -↑w.length)=if slot i then 3 else 6 := by
  obtain ⟨a,h⟩ := g
  obtain ⟨l,v⟩ := List.getElem?_eq_some_iff.mp a
  rw [show ↑i- -↑w.length=(↑w.length+↑i:Int) by omega,loaded w i l,v]
  by_cases e : i%2=0
  · simp [load,slot,late,block,e]
  simp [load,slot,late,relay,show i%2=1 by omega,show w.length%2=1 by omega]

theorem wireBit : run (board w) (check i) (wire w i)=slot i := by
  have u := qualified g
  rw [board,check,wire]
  cases e : slot i <;> rw [e] at u
  · have z := arrives (s:=line w) (k:=i) (p:= -(w.length:Int)) (b:=true) u
    exact z.1
  have z := write (s:=line w) (k:=i) (p:= -(w.length:Int)) (b:=true) (a:=true) u
  simp only [if_true,Int.sub_zero]
  exact z.1

theorem reconnect :
    cut w i=run (row (replace (line w) (↑w.length+↑i) (cold i))) (check i) := by
  have u := qualified g
  rw [cut,board,wire,check,cold,show ↑w.length+↑i=(↑i- -↑w.length:Int) by omega]
  cases e : slot i <;> rw [e] at u
  · have z := rear (s:=line w) (k:=i) (p:= -(w.length:Int)) (b:=true) u false 1
    simp only [if_false,Bool.false_eq_true]
    rw [show port (-↑w.length)-50=port (-↑w.length)+(↑(17*1:Nat)-67) by omega]
    exact z
  simp only [if_true,Int.sub_zero]
  exact output (s:=line w) (k:=i) (p:= -(w.length:Int)) u

theorem earlier (t : Nat) (e : t≤check i) : ¬alarm.fires (run (board w) t) := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g.1
  rw [sound]
  rintro ⟨j,rfl,_⟩
  unfold date delay check period at e
  split at e <;> split at e <;> omega

theorem veto (t : Nat) :
    alarm.fires (run (cut w i) t) ↔ ∃j,j≠i ∧ check i+t=date w j ∧ Target w j := by
  have z : atPort (run (cut w i) t) 0=run (cut w i) t := by
    funext q
    rw [atPort,show port 0+q=q by unfold port;omega]
  have u : ∀v,¬Rings (cold i) v := by
    intro v
    cases e : slot i <;> simp [cold,Rings,e]
  rw [←z,reconnect g,←run_add,surviving u]
  constructor
  · rintro ⟨n,v,r,a,h⟩
    obtain ⟨j,l,rfl,b⟩ := (addresses w _ _).mp h
    exact ⟨j,by omega,by rw [r,date,show n=w.length+j by omega],b⟩
  rintro ⟨j,e,q,b⟩
  exact ⟨w.length+j,delay w.length j,q,by omega,
    (addresses _ _ _).mpr ⟨j,by omega,rfl,b⟩⟩

theorem only (e : ∀j,Target w j → j=i) : ¬alarm.eventually (cut w i) := by
  rintro ⟨t,h⟩
  obtain ⟨j,q,_,r⟩ := (veto g t).mp h
  exact q (e j r)

end Rule30.ForwardLoom.Forge
