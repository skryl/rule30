import Rule30.ForwardRhythmPort

/-!
Reading the same ray twice gives a one if it changes. Otherwise a
second, shorter trip distinguishes a zero from the end signal.
No timing or pair coincidence enters the symbol test.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardBounce (Desk coast AtLevel)
open ForwardEdge (Port At)
open ForwardLocal (now)

structure Hit where
  port : Port
  long : Nat
  short : Nat
  clock : Int
  bit : Option Bool

def Hit.out (d : Nat) (e : Hit) : Desk := coast d e.port.pose (e.port.pose.time+(e.long+e.short))
def Hit.save (d : Nat) (e : Hit) : Port := ⟨e.out d,e.port.lower⟩

def Read (d : Nat) (a : Desk) (x : Int) (e : Hit) :=
  Seek a e.port ∧ ∃ y, Race d 1 8 x e.long y ∧
    if changed d e.port e.long then e.short=0 ∧ e.clock=y ∧ e.bit=some true
    else Race d 32 32 y e.short e.clock ∧
      e.bit=(if changed d e.port (e.long+e.short) then some false else none)

variable {p : Program} {d O n j T : Nat} {a : Desk} {e g : Hit} {x : Int}

theorem Read.unique (f : Read d a x e) (h : Read d a x g) : e=g := by
  cases e with
  | mk z u v r b =>
    cases g with
    | mk z' u' v' r' b' =>
      obtain ⟨s,_,i,k⟩ := f
      obtain ⟨s',_,i',k'⟩ := h
      simp only at s i k s' i' k'
      obtain rfl := s.unique s'
      obtain ⟨rfl,rfl⟩ := i.unique i'
      split at k
      · rename_i t
        rw [if_pos t] at k'
        obtain ⟨rfl,rfl,rfl⟩ := k
        obtain ⟨rfl,rfl,rfl⟩ := k'
        rfl
      rename_i t
      rw [if_neg t] at k'
      obtain ⟨rfl,rfl⟩ := k.1.unique k'.1
      rw [k.2,k'.2]

theorem reach (g : At p O e.port j T)
    {k U : Nat} (i : T+(e.long+e.short)=U) (h : AtLevel U k) (l : j≤k) :
    Ready p O (e.out (data p).length) ∧ O+(e.out (data p).length).time=U := by
  have q := g.date
  have r := g.level
  rw [←q] at r
  have m : O+(e.port.pose.time+(e.long+e.short))=U := by rw [←Nat.add_assoc,q,i]
  rw [←m] at h
  exact ⟨(ready g).move r (Nat.le_add_right ..) h l,m⟩

theorem high (r : Ready p O a) (i : O+a.time=T) (h : AtLevel T (3*n+3)) :
    ∃ e, Read (data p).length a (width (data p).length n) e ∧
      At p O e.port (3*n+3) T ∧ e.long=8*unit n ∧ e.short=0 ∧
      e.clock=width (data p).length (n+1) ∧ e.bit=some true := by
  obtain ⟨z,s,g⟩ := r.seek i h
  have e : changed (data p).length z (8*unit n)=true :=
    classify g 1 (by rw [unit,Nat.pow_add,show 2^3=8 from rfl];omega)
  refine ⟨⟨z,8*unit n,0,width (data p).length (n+1),some true⟩,⟨s,_,first _ _,?_⟩,g,rfl,rfl,rfl,rfl⟩
  simp [e]

theorem low (r : Ready p O a) (i : O+a.time=T) (h : AtLevel T (3*n+1)) :
    ∃ e, Read (data p).length a (width (data p).length n) e ∧
      At p O e.port (3*n+1) T ∧ e.long=8*unit n ∧ e.short=2*unit n ∧
      e.clock=width (data p).length (n+1) ∧ e.bit=some false := by
  obtain ⟨z,s,g⟩ := r.seek i h
  have e : changed (data p).length z (8*unit n)=false :=
    classify g 4 (by rw [unit,Nat.pow_succ];omega)
  have u : changed (data p).length z (8*unit n+2*unit n)=true :=
    classify g 5 (by rw [unit,Nat.pow_succ];omega)
  refine ⟨⟨z,8*unit n,2*unit n,width (data p).length (n+1),some false⟩,⟨s,_,first _ _,?_⟩,g,rfl,rfl,rfl,rfl⟩
  simp [e,u,second]

theorem halt (r : Ready p O a) (i : O+a.time=T) (h : AtLevel T (3*n+2)) :
    ∃ e, Read (data p).length a (width (data p).length (n+1)) e ∧
      At p O e.port (3*n+2) T ∧ e.long=8*unit (n+1) ∧ e.short=2*unit (n+1) ∧
      e.clock=width (data p).length (n+2) ∧ e.bit=none := by
  obtain ⟨z,s,g⟩ := r.seek i h
  have e : changed (data p).length z (8*unit (n+1))=false :=
    classify g 16 (by rw [eight,unit,Nat.pow_add,show 2^2=4 from rfl];omega)
  have u : changed (data p).length z (8*unit (n+1)+2*unit (n+1))=false :=
    classify g 20 (by rw [eight,unit,Nat.pow_add,show 2^2=4 from rfl];omega)
  refine ⟨⟨z,8*unit (n+1),2*unit (n+1),width (data p).length (n+1+1),none⟩,⟨s,_,first _ _,?_⟩,g,rfl,rfl,rfl,rfl⟩
  simp [e,u,second]

end Rule30.ForwardRhythm
