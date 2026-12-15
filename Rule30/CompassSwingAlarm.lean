import Rule30.CompassSwingOrder

/-!
The first generated flag yields the earliest low sample.
The same one-counter walk gives later low samples without
bound, on the unmodified Siren input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Siren (after target input Output flag)

variable {p : Target} {w : Word} {m t : Nat} {r : Int}

theorem prior (g : Hit p w m t r) :
    ∃ i, 4*i≤m ∧ p.marked (after (initial p.prog w) i) := by
  have e := (exactly p w m).mp ⟨t,r,g⟩
  have z : Siren.Burst (after (Siren.start p w) (m+1)).tape := by
    rw [Siren.add]
    exact Siren.suffix p _ e
  obtain ⟨i,a,b⟩ := (Siren.onset p w (m+1)).mp ((Siren.test _).mpr z)
  exact ⟨i,by omega,b⟩

theorem first (p : Target) (w : Word) (i : Nat)
    (h : Siren.First p (initial p.prog w) i) :
    ∃ t r, Hit p w (4*i) t r ∧
      ∀ m s j, Hit p w m s j → 4*i≤m ∧ t≤s := by
  obtain ⟨_,_,a,b,_⟩ := Siren.generated p w i h
  have e : Output p (after (Siren.start p w) (4*i))=flag := by
    rw [a];exact b
  obtain ⟨t,r,g⟩ := (exactly ..).mpr e
  refine ⟨t,r,g,?_⟩
  intro m s j k
  obtain ⟨u,v,z⟩ := prior k
  have l : i≤u := Nat.le_of_not_gt (fun lt => h.2 u lt z)
  refine ⟨by omega,?_⟩
  by_cases f : 4*i=m
  · subst m
    exact Nat.le_of_eq (g.unique k).1
  exact Nat.le_of_lt (g.earlier k (by omega))

theorem recurring (p : Target) (w : Word) (h : Halts next p.marked (initial p.prog w))
    (n : Nat) : ∃ m≥4*n+1, ∃ t>m, ∃ r, Hit p w m t r := by
  obtain ⟨m,a,j,v,f⟩ := Siren.growth p w h n
  obtain ⟨k,e⟩ : ∃ k, 2^n=k+1 := ⟨2^n-1,by have := Nat.two_pow_pos n;omega⟩
  rw [e,Siren.more,List.cons_append] at f
  have g : Output p (after (Siren.start p w) (m+1))=flag := by
    rw [Siren.add,f,Siren.pulse]
    exact Siren.aux p j 1 (by decide)
  obtain ⟨t,r,z⟩ := (exactly ..).mpr g
  exact ⟨m+1,by omega,t,z.physical.1,r,z⟩

theorem exact (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      Alarm (target p).prog.size (width p) (input p w) := by
  constructor
  · intro h
    obtain ⟨i,g⟩ := (Siren.earliest p w).mp h
    obtain ⟨t,r,k,_⟩ := first p w i g
    exact ⟨_,_,_,k⟩
  rintro ⟨m,t,r,z⟩
  obtain ⟨i,_,g⟩ := prior (show Hit p w m t r from z)
  exact ⟨i,g⟩

end Rule30.Rotor.Front.Pair.Compass.Swing
