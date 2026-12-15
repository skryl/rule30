import Rule30.TransitBracketBinary
import Rule30.TransitBracketHex
import Rule30.CompassQueueFilterMark
import Rule30.CompassBellOrbit

/-!
A finite bracket always exists, for every marked table. It exists
for an empty-tape detector whenever any input fails to empty.
The width can depend on the table and the preparation scheme.
-/
namespace Rule30.Transit.Bracket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (Target)
open CTS (Program Config initial next halted)
open Queue.Filter (Mark)

def stops (p : Program) (w : Word) := Halts next halted (initial p w)

theorem pad (p : Program) (w : Word) (n : Nat) :
    stops p (List.replicate (n*p.size) false++w) ↔ stops p w := by
  have consume (k : Nat) (q : Fin p.size) :
      Halts next halted (⟨q,List.replicate k false++w⟩ : Config p) ↔
        Halts next halted (⟨⟨(q.val+k)%p.size,Nat.mod_lt _ p.positive⟩,w⟩ : Config p) := by
    induction k generalizing q with
    | zero => simp [Nat.mod_eq_of_lt q.isLt]
    | succ k ih =>
      let r : Fin p.size := ⟨(q.val+1)%p.size,Nat.mod_lt _ p.positive⟩
      have b := ih r
      have eq : (⟨(r.val+k)%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=
          ⟨(q.val+(k+1))%p.size,Nat.mod_lt _ p.positive⟩ := by
        apply Fin.ext
        dsimp only [r]
        rw [Nat.mod_add_mod,show q.val+1+k=q.val+(k+1) by omega]
      rw [eq] at b
      rw [←b,List.replicate_succ,List.cons_append]
      constructor
      · rintro ⟨t,h⟩
        cases t with
        | zero => contradiction
        | succ t => exact ⟨t,h⟩
      rintro ⟨t,h⟩
      exact ⟨t+1,h⟩
  have g := consume (n*p.size) ⟨0,p.positive⟩
  have e : (⟨(0+n*p.size)%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=⟨0,p.positive⟩ :=
    Fin.ext (by simp)
  rw [e] at g
  exact g

namespace Plan

def marked (f : Plan Word) (p : Target) := { f with positive := Mark p }
def empty (f : Plan Word) (p : Program) := { f with positive := stops p }

structure Spaced (f : Plan Word) (d : Nat) : Prop where
  small : ∀ x, f.age []≤f.age x
  long : ∀ x, x.length≤f.age x
  agree : ∀ x, f.age x%d=f.age []%d

variable {f : Plan Word} {d m : Nat}

theorem Spaced.phase (e : f.Spaced d) (h : m ∣ d) (x y : Word) :
    f.age x%m=f.age y%m := by
  rw [←Nat.mod_mod_of_dvd _ h,e.agree x,←e.agree y,Nat.mod_mod_of_dvd _ h]

theorem Spaced.marked (e : f.Spaced d) (p : Target) :
    ∃ L, ∀ m, m ∣ d → (f.marked p).bracket m L := by
  obtain ⟨w,b⟩ := Queue.Filter.can_mark p []
  let y := false::w
  let z := List.replicate (f.age y) false
  have a : f.age y≤f.age z := by simpa only [z,List.length_replicate] using e.long z
  refine ⟨f.age z,?_⟩
  intro m h
  exact ⟨[],y,z,Queue.Filter.zero_quiet p 0,b,Queue.Filter.zero_quiet p _,e.small _,a,
    Nat.le_add_left ..,e.phase h _ _,e.phase h _ _⟩

theorem Spaced.empty (e : f.Spaced d) (p : Program) {x : Word} (miss : ¬stops p x) :
    ∃ L, ∀ m, m ∣ d → (f.empty p).bracket m L := by
  let y := List.replicate (f.age x*p.size) false++[]
  let z := List.replicate (f.age y*p.size) false++x
  have a : f.age x≤f.age y := by
    have l := e.long y
    simp only [y,List.length_append,List.length_nil,List.length_replicate,Nat.add_zero] at l
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ p.positive) l
  have b : f.age y≤f.age z := by
    have l : f.age y*p.size+x.length≤f.age z := by
      simpa only [z,List.length_append,List.length_replicate] using e.long z
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ p.positive)
      (Nat.le_trans (Nat.le_add_right ..) l)
  refine ⟨f.age z,?_⟩
  intro m h
  exact ⟨x,y,z,miss,(pad p [] _).mpr ⟨0,rfl⟩,fun u => miss ((pad p x _).mp u),
    a,b,Nat.le_add_left ..,e.phase h _ _,e.phase h _ _⟩

end Plan
end Rule30.Transit.Bracket
