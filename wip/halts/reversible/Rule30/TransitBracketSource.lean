import Rule30.TransitBracketDelay
import Rule30.TransitBellWrite

/-!
Place two ones among zeros on the three-entry pilot. Their phases
may be exchanged without changing the count of ones. The ordered
pair (1,0) sends a freshly written bit to the mark, while (0,1)
enters a silent cycle. Two extra trailing zeros silence the former.
-/
namespace Rule30.Transit.Bracket.Pilot
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot Target)
open CTS (Config next)
open Pulse (Word)
open Queue.Filter (Mark)
open List (replicate)

def pair (i j n : Nat) : Word :=
  replicate i false ++ true::(replicate (j-i-1) false ++ true::replicate (n-j-1) false)

def reaches (p : Target) (j : Nat) (w : Word) :=
  Halts next p.marked (⟨Bell.phase p j,w⟩ : Config p.prog)

theorem first (p : Target) (w : Word) : Mark p w ↔ reaches p 0 w := by
  have h : Bell.phase p 0=⟨0,p.prog.positive⟩ := Fin.ext (Nat.zero_mod _)
  rw [reaches,h]
  rfl

theorem zeros (p : Target) (j n : Nat) (w : Word) :
    reaches p j (replicate n false++w) ↔ reaches p (j+n) w := by
  have a := Stride.Chime.rotation p w n (Bell.phase p j)
  have e : (⟨((Bell.phase p j).val+n)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩ :
      Fin p.prog.size)=Bell.phase p (j+n) := Fin.ext (Nat.mod_add_mod ..)
  rw [e] at a
  exact a

theorem emit (p : Target) (j : Nat) (w : Word) (h : Bell.phase p j≠p.mark) :
    reaches p j (true::w) ↔ reaches p (j+1) (w++p.prog.rules (Bell.phase p j)) := by
  have e : p.inc (Bell.phase p j)=Bell.phase p (j+1) := Fin.ext (Nat.mod_add_mod ..)
  have f : next (⟨Bell.phase p j,true::w⟩ : Config p.prog)=
      ⟨Bell.phase p (j+1),w++p.prog.rules (Bell.phase p j)⟩ := by rw [←e];rfl
  constructor
  · rintro ⟨t,g⟩
    cases t with
    | zero => exact False.elim (h g.1)
    | succ t => rw [iterateSource,f] at g; exact ⟨t,g⟩
  rintro ⟨t,g⟩
  exact ⟨t+1,by rw [iterateSource,f];exact g⟩

theorem two {p : Target} {i j n : Nat}
    (l : i<j) (r : j<n) (a : Bell.phase p i≠p.mark) (b : Bell.phase p j≠p.mark) :
    Mark p (pair i j n) ↔ reaches p n
      (p.prog.rules (Bell.phase p i)++p.prog.rules (Bell.phase p j)) := by
  rw [first,pair,zeros,Nat.zero_add,emit _ _ _ a,List.append_assoc,List.cons_append,
    zeros,show i+1+(j-i-1)=j by omega,emit _ _ _ b,List.append_assoc,zeros,
    show j+1+(n-j-1)=n by omega]

theorem cycle : ¬reaches pilot 0 [true,false,false,true] := by
  let x : Config pilot.prog := ⟨Bell.phase pilot 0,[true,false,false,true]⟩
  have a : iterateSource next x 6=x := rfl
  have b : ∀ i : Fin 6, ¬pilot.marked (iterateSource next x i.val) := by
    unfold Target.marked
    decide +kernel
  rintro ⟨t,g⟩
  change pilot.marked (iterateSource next x t) at g
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<6
    · exact b ⟨t,h⟩ g
    rw [show t=t-6+6 by omega] at g
    change pilot.marked (iterateSource next (iterateSource next x 6) (t-6)) at g
    rw [a] at g
    exact ih _ (by omega) g

theorem rotated : ¬reaches pilot 2 [false,true,true,false] := by
  rintro ⟨t,g⟩
  exact cycle ⟨t+2,g⟩

theorem index {i j : Nat} (h : i%3=j%3) : Bell.phase pilot i=Bell.phase pilot j :=
  Fin.ext h

variable {i j n : Nat}

theorem silent (l : i<j) (r : j<n) (a : i%3=0) (b : j%3=1) (c : n%3=0) :
    ¬Mark pilot (pair i j n) := by
  have f : Bell.phase pilot i=Bell.phase pilot 0 := index a
  have g : Bell.phase pilot j=Bell.phase pilot 1 := index b
  have h : Bell.phase pilot n=Bell.phase pilot 0 := index c
  rw [two l r (by rw [f];decide) (by rw [g];decide),f,g,reaches,h]
  exact cycle

theorem hit (l : i<j) (r : j<n) (a : i%3=1) (b : j%3=0) (c : n%3=0) :
    Mark pilot (pair i j n) := by
  have f : Bell.phase pilot i=Bell.phase pilot 1 := index a
  have g : Bell.phase pilot j=Bell.phase pilot 0 := index b
  have h : Bell.phase pilot n=Bell.phase pilot 0 := index c
  rw [two l r (by rw [f];decide) (by rw [g];decide),f,g,reaches,h]
  exact ⟨2,rfl,rfl⟩

theorem longer (l : i<j) (r : j<n) (a : i%3=1) (b : j%3=0) (c : n%3=0) :
    ¬Mark pilot (pair i j (n+2)) := by
  have f : Bell.phase pilot i=Bell.phase pilot 1 := index a
  have g : Bell.phase pilot j=Bell.phase pilot 0 := index b
  have h : Bell.phase pilot (n+2)=Bell.phase pilot 2 := index (by omega)
  rw [two l (show j<n+2 by omega) (by rw [f];decide) (by rw [g];decide),f,g,reaches,h]
  exact rotated

end Rule30.Transit.Bracket.Pilot