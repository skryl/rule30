import Rule30.BobbinLogicPendulumFace

/-! The first high in the measured binary queue performs the branch
itself. It occurs after exactly t modulo three initial zero commands.
The resulting appendant can be any of the five original rules. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)
set_option Elab.async false

def date (n t : Nat) := stamp (tape n) (t+2)+t%3

def Picks (n t : Nat) (p : Digit) :=
  ∃v : Word,queue n (t+2)=List.replicate (t%3) false++true::v ∧
    line source (tape n) (date n t)=true::v ∧ phase (date n t)=p ∧
    line source (tape n) (date n t+1)=v++birth p

def choice (t : Nat) (d : Digit) := 3+d+phase (t%3)

theorem face.blanks (t : Nat) :
    ∃w,children (face (t+1))=List.replicate (t%3) false++true::w := by
  have h : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  unfold face
  rcases h with h|h|h
  · rw [h,show (t+1)%3=1 by omega]
    exact ⟨[false,false,false,false,false,false,true,false,false],rfl⟩
  · rw [h,show (t+1)%3=2 by omega]
    exact ⟨[false,false,false,false],rfl⟩
  rw [h,show (t+1)%3=0 by omega]
  exact ⟨[true,false],rfl⟩

theorem blanks (p : Digit) (k : Nat) : (scan p (List.replicate k false)).ones=[] := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,scan]
    exact ih _

theorem advance (q j : Nat) : phase (q+j)=phase q+phase j := by
  induction j with
  | zero => exact (show ∀i : Digit,i=i+0 by decide) _
  | succ j ih =>
    rw [Nat.add_succ,phase.add,ih,phase.add]
    exact (show ∀i j : Digit,i+j+1=i+(j+1) by decide) _ _

variable {n t : Nat}

theorem locate (h : Sync n t) :
    phase (date n t)=choice t (delta 2 (rep block (n+1)) t) := by
  have a := write n t h
  rw [←install,←Fifo.exact,read,scan.write] at a
  rw [date,advance,choice,stamp,a]

theorem select (h : Sync n t) : Picks n t (choice t (delta 2 (rep block (n+1)) t)) := by
  obtain ⟨r,e⟩ := leading h
  obtain ⟨w,z⟩ := face.blanks t
  have g : queue n (t+2)=List.replicate (t%3) false++true::(w++children r) := by
    rw [next,e,show ∀x y,children (x++y)=children x++children y from
      fun _ _ => List.flatMap_append,z,List.append_assoc,List.cons_append]
  have a := sweep (x:=List.replicate (t%3) false) g
  rw [List.length_replicate,blanks,show children []=[] by rfl,List.append_nil] at a
  refine ⟨_,g,a,locate h,?_⟩
  have b := sweep (x:=[true]) (y:=w++children r) (t:=date n t) a
  change line source (tape n) (date n t+1)=(w++children r)++(birth (phase (date n t))++[]) at b
  rw [List.append_nil] at b
  rwa [locate h] at b

theorem inject (t : Nat) (d e : Digit) : choice t d=choice t e ↔ d=e := by
  exact (show ∀i j k : Digit,3+j+i=3+k+i ↔ j=k by decide) _ _ _

theorem five (t n m : Nat) (e : n+1=modulus t*m) :
    Picks n t (choice t (phase m*offset t)) := by
  have a := (periodic t _).mpr ⟨m,e⟩
  have g := select a
  rwa [e,(multiple _ _).2] at g

theorem distinct (t : Nat) (a : offset t≠0) (m v : Nat) :
    birth (choice t (phase m*offset t))=birth (choice t (phase v*offset t))
      ↔ m%5=v%5 := by
  rw [show ∀i j : Digit,birth i=birth j ↔ i=j by decide,inject,
    (show ∀i j k : Digit,i≠0 → (j*i=k*i ↔ j=k) by decide) _ _ _ a]
  exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
