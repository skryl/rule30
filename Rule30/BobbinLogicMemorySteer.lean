import Rule30.BobbinLogicMemoryFrame

/-! Three cursor coordinates can be set independently on each
branch, even though the second input is just the first shifted by
one. This lets the payload run behind arbitrary controller debris. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Action (act rep)
set_option Elab.async false

def up (w : Tape) := Suffix.rotate 1 w

theorem up.append (a b : Tape) : up (a++b)=up a++up b := List.map_append

def Adjust (s t w : Tape) (i j : Digit) :=
  act w s=s ∧ act (up w) t=t ∧ Action.shift w s=i ∧ Action.shift (up w) t=j

variable {s t u v : Tape} {i j k l : Digit}

theorem Adjust.apply (h : Adjust s t u i j) (a b : Digit) :
    act u (s++[a])=s++[a+i] ∧ act (up u) (t++[b])=t++[b+j] := by
  rw [Action.last,Action.last,h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨rfl,rfl⟩

theorem Adjust.plus (h : Adjust s t u i j) (g : Adjust s t v k l) :
    Adjust s t (u++v) (i+k) (j+l) := by
  unfold Adjust
  rw [up.append,Action.append,Action.append,Action.shift.product,Action.shift.product,
    h.1,h.2.1,h.2.2.1,h.2.2.2,g.1,g.2.1,g.2.2.1,g.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Adjust.zero (s t : Tape) : Adjust s t [] 0 0 := by
  have f (x : Tape) : Action.shift [] x=0 := by rw [Action.shift,(Drift.Sends.empty x).2];rfl
  exact ⟨Action.none _,Action.none _,f _,f _⟩

theorem Adjust.all (h : Adjust s t u 1 0) (g : Adjust s t v 0 1) (a b : Digit) :
    ∃w,Adjust s t w a b := by
  have c (n : Nat) : Adjust s t (rep u n) (phase n) 0 := by
    induction n with
    | zero => exact zero _ _
    | succ n ih => rw [Action.rep.back,phase.add];exact ih.plus h
  have d (n : Nat) : Adjust s t (rep v n) 0 (phase n) := by
    induction n with
    | zero => exact zero _ _
    | succ n ih => rw [Action.rep.back,phase.add];exact ih.plus g
  have z := (c a.val).plus (d b.val)
  rw [(show ∀i : Digit,phase i.val+0=i by decide) a,
    (show ∀i : Digit,0+phase i.val=i by decide) b] at z
  exact ⟨_,z⟩

def Steer (s t : Tape) :=
  ∀a b : Tape,a.length=s.length → b.length=t.length → ∃w,act w s=a ∧ act (up w) t=b

theorem Steer.base : Steer [] [] := by
  intro a b l g
  rw [List.eq_nil_of_length_eq_zero l,List.eq_nil_of_length_eq_zero g]
  exact ⟨[],rfl,rfl⟩

theorem Steer.extend (f : Steer s t) (h : Adjust s t u 1 0) (g : Adjust s t v 0 1)
    (a b : Digit) : Steer (s++[a]) (t++[b]) := by
  intro x y m n
  rw [List.length_append] at m n
  obtain ⟨r,c,rfl,l⟩ := Action.split (k:=s.length) m
  obtain ⟨z,d,rfl,o⟩ := Action.split (k:=t.length) n
  obtain ⟨w,A,B⟩ := f r z l o
  have q (i j k : Digit) : ∃x,i+x+k=j := ⟨j-i-k,(show ∀i j k : Digit,i+(j-i-k)+k=j by decide) _ _ _⟩
  obtain ⟨i,C⟩ := q a c (Action.shift w s)
  obtain ⟨j,D⟩ := q b d (Action.shift (up w) t)
  obtain ⟨p,E⟩ := h.all g i j
  refine ⟨p++w,?_,?_⟩
  · rw [Action.append,(E.apply a b).1,Action.last,A,C]
  rw [up.append,Action.append,(E.apply a b).2,Action.last,B,D]

theorem steerThree : Steer [1,2,3] [2,2,3] := by
  have a := Steer.base.extend
    (u:=[3]) (v:=[2]) (by unfold Adjust;decide) (by unfold Adjust;decide) 1 2
  have b := a.extend (u:=[4]) (v:=[1,4,4,4,4])
    (by unfold Adjust;decide +kernel) (by unfold Adjust;decide +kernel) 2 2
  exact b.extend (u:=[3,0,3,3,3,3]) (v:=[1,1,1,0,1,1])
    (by unfold Adjust;decide +kernel) (by unfold Adjust;decide +kernel) 3 3

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
