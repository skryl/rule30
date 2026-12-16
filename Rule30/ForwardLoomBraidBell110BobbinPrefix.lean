import Rule30.ForwardLoomBraidBell110BobbinVeto

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (load code compiled)
def encoded (w : Word) := field (compiled w)
def endSite (w : Word) := 5*(code w).length+8

theorem peel (b : Bool) (u : Word) (n : Nat) :
    field (load (b::u)) ↑(5+n:Nat)=field (load u) ↑n := by
  rw [read,read,load,load,List.flatMap_cons,List.append_assoc,List.append_assoc]
  have a : (Logic.bit b).length=5 := by cases b <;> rfl
  rw [List.getElem?_append_right (by omega),a,Nat.add_sub_cancel_left,List.append_assoc]

theorem mark (u : Word) (n : Nat) :
    field (load u) ↑(5*n+3:Nat)=true ↔ n=u.length+1 := by
  induction u generalizing n with
  | nil =>
    by_cases h : n<4
    · rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
    have v := blank (load []) ↑(5*n+3:Nat) (by rw [Fifo.load.length,List.length_nil];omega)
    rw [v];simp [show n≠1 by omega]
  | cons b u ih =>
    cases n with
    | zero =>
      have a : field (load (b::u)) 3=false := by
        change field (load (b::u)) ↑(3:Nat)=false
        rw [read (i:=3),load,List.flatMap_cons]
        cases b <;> rfl
      rw [show (↑(5*0+3:Nat):Int)=3 by decide,a]
      simp
    | succ n =>
      rw [show 5*(n+1)+3=5+(5*n+3) by omega,peel,ih,List.length_cons]
      omega

theorem record (u : Word) (n : Nat) (l : n<u.length) :
    field (load u) ↑(5*n+2:Nat)=u[n] := by
  induction u generalizing n with
  | nil => simp at l
  | cons b u ih =>
    cases n with
    | zero =>
      rw [read,load,List.flatMap_cons]
      cases b <;> rfl
    | succ n =>
      rw [show 5*(n+1)+2=5+(5*n+2) by omega,peel,ih _ (by rw [List.length_cons] at l;omega)]
      rfl

theorem sentinel (w : Word) (n : Nat) :
    encoded w ↑(5*n+3:Nat)=true ↔ n=(code w).length+1 :=
  mark _ _

theorem unique (w : Word) (i : Nat) (g : i%5=3) :
    encoded w i=true ↔ i=endSite w := by
  rw [show i=5*(i/5)+3 by omega,sentinel,endSite]
  omega

theorem chunks {v w : Word} (h : v.flatMap Fifo.chunk=w.flatMap Fifo.chunk) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [Fifo.chunk] at h
  | cons a v ih =>
    cases w with
    | nil => cases a <;> simp [Fifo.chunk] at h
    | cons b w =>
      cases a <;> cases b <;> simp [Fifo.chunk] at h
      · rw [ih h]
      rw [ih h]

theorem prefixFree (u v : Word) (g : ∀i : Nat,i≤endSite u → encoded u i=encoded v i) : u=v := by
  have a := g (endSite u) (Nat.le_refl _)
  have b := (unique u (endSite u) (by unfold endSite;omega)).mpr rfl
  have c := (unique v (endSite u) (by unfold endSite;omega)).mp (a.symm.trans b)
  have m : (code u).length=(code v).length := by unfold endSite at *;omega
  have e : code u=code v := by
    apply List.ext_getElem m
    intro i l r
    rw [←record _ _ l,←record _ _ r]
    exact g _ (by unfold endSite;omega)
  rw [Fifo.code,Fifo.code] at e
  exact chunks (List.append_cancel_left (List.append_cancel_right e))

end Rule30.ForwardLoom.Bobbin.Port
