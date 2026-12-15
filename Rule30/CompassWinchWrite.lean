import Rule30.CompassWinchCoast

/-!
A nonempty appendant sends the same pair through all surviving symbols.
The successful return lands deeper than its last survey rating and needs
no westward reset at the moving source.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch budget body)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk stage scale)
open Trident (Bank)

inductive Write (d : Nat) : Word → Desk → Bank → Desk → Bank → Prop
  | idle {a u} : Write d [] a u a u
  | put {a u b v c z j s l} : l≠[] → Probe d (body l) a u b v j s →
      Return d j b v s c z → Write d l a u c z

variable {d n : Nat} {p : Program} {w r l : Word} {a b c : Desk} {u v z : Bank}

theorem Write.unique (f : Write d l a u b v) (g : Write d l a u c z) : b=c ∧ v=z := by
  cases f with
  | idle =>
    cases g with
    | idle => exact ⟨rfl,rfl⟩
    | put e _ _ => exact False.elim (e rfl)
  | put e f k =>
    cases g with
    | idle => exact False.elim (e rfl)
    | put _ g y =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := f.unique g
      exact k.unique y

theorem Good.write (g : Good p w a u) (h : launch 0 w+a.time=stage n r) (l : Word) :
    ∃ b v m, Write (width p) l a u b v ∧ Good p w b v ∧
      launch 0 w+b.time=stage m (r++l) ∧ n≤m := by
  by_cases e : l=[]
  · rw [e,List.append_nil]
    exact ⟨_,_,n,.idle,g,h,Nat.le_refl _⟩
  let d := width p
  let S := span d n r
  let E := 8*age d n (r++l)
  obtain ⟨c,q,j,y,o,k⟩ := g.probe h l
  have v := large d n r e
  rw [←cost] at v
  rw [←cost] at o
  have a' := capture o v
  obtain ⟨i,t,m,l',u',p',f,z⟩ := expand k o v
  rw [cost] at a'
  change E+t=8^m*E at z
  change Capture _ (↑E-2*(S:Int)) (E-2*S) E _ at a'
  have v' : 4*S≤E := large d n r e
  have H : budget d (16*scale n r)+(E-2*S+t)=age d (n+(m+1)) (r++l) := by
    have r1 : budget d (16*scale n r)=2*S := by
      rw [show 16*scale n r=2*(8*scale n r) by omega,ForwardLocal.rate]
      rfl
    rw [r1,age,shifted,ForwardLocal.rate,ForwardLocal.rate d 8]
    change 2*S+(E-2*S+t)=8^m*E
    omega
  obtain ⟨b,j',e',h'⟩ := rejoin j y H p' l' u'
  refine ⟨b,_,_,.put e q ⟨E-2*S,E,_,t,?_,f,j'⟩,e',h',by omega⟩
  simpa only [E,S,Int.natCast_mul] using a'

end Rule30.Rotor.Front.Pair.Compass.Winch
