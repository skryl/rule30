import Rule30.CompassSirenTap

/-!
Recovering a prefix uses two calibrated lower taps at most
per letter. The stored delimiter test does not ask for a phase,
an instruction index or a tape length. It applies at launches.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Queue (Panel)
open CTS (Program Config)

variable (q : Panel)

def scan (x : Row) (j : Nat) : Word → Word → Prop
  | _, [] => True
  | u, b::v => probe q x j u=some b ∧ scan x j (u++[b]) v

def Data (x : Row) (v : Word) :=
  ∃ j, q.touch x j ∧ scan q x j [] v

def Stored (x : Row) := ∃ u, Data q x (u++[true,true])

def Pair (x : Row) := Data q x [true,true]

theorem scans (j : Nat) (u w v : Word) :
    scan q (q.deck j (u++w)) j u v ↔ ∃ z : Word, w=v++z := by
  induction v generalizing w u with
  | nil => simp [scan]
  | cons b v ih =>
    rw [scan,read]
    cases w with
    | nil => simp
    | cons a w =>
      rw [List.head?_cons,Option.some.injEq]
      have h := ih (u++[a]) w
      rw [List.append_assoc,List.singleton_append] at h
      constructor
      · rintro ⟨rfl,g⟩
        obtain ⟨z,rfl⟩ := h.mp g
        exact ⟨z,rfl⟩
      rintro ⟨z,f⟩
      rw [List.cons_append] at f
      obtain ⟨rfl,rfl⟩ := List.cons.inj f
      exact ⟨rfl,h.mpr ⟨z,rfl⟩⟩

theorem decoded (j : Nat) (w v : Word) :
    Data q (q.deck j w) v ↔ ∃ z : Word, w=v++z := by
  have f := scans q j [] w v
  rw [List.nil_append] at f
  constructor
  · rintro ⟨i,a,b⟩
    rw [q.unique a (q.touched ..)] at b
    exact f.mp b
  exact fun h => ⟨j,q.touched ..,f.mpr h⟩

theorem content (j : Nat) (w : Word) :
    Stored q (q.deck j w) ↔ Burst w := by
  simp only [Stored,Burst,decoded,List.append_assoc,List.cons_append,List.nil_append]

theorem two (j : Nat) (w : Word) :
    Pair q (q.deck j w) ↔ ∃ z : Word, w=true::true::z := decoded .. 

theorem rawPair (x : Row) :
    Pair q x ↔ ∃ j, q.touch x j ∧
      changed q x j [] 1=true ∧ changed q x j [true] 1=true := by
  simp only [Pair,Data,scan,probe,List.nil_append,and_true]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  split <;> split <;> simp_all
  all_goals split <;> simp_all

variable {p : Program} {c : Config p} {x : Row}

theorem stored (h : Queue.State c x) :
    Stored (Queue.panel p) x ↔ alarm c.tape=true := by
  obtain ⟨j,_,rfl⟩ := h
  rw [test]
  exact content ..

theorem pair (h : Queue.State c x) :
    Pair (Queue.panel p) x ↔ ∃ z : Word, c.tape=true::true::z := by
  obtain ⟨j,_,rfl⟩ := h
  exact two ..

end Rule30.Rotor.Front.Pair.Compass.Siren
