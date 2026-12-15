import Rule30.CompassQueueFlareEdge
import Rule30.CompassQueueFlareVerdict

/-! Identify the end of the prepared prefix by a literal change at
the first departure from the periodic wall. This moving event is a
proof aid. The stationary detector still uses only sites −2 to 1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
namespace Rim
open Center.Reverse (word)

def Boundary (x : Row) (a : Int) := ∃ p, Base x a p ∧ x a≠bit p

def trigger (x : Row) := ∃ a, Boundary x a ∧ word x a 6=42

theorem boundary {x : Row} {a : Int} {k : Nat}
    (e : Edge x a (phase k) (label k)) : Boundary x a := by
  refine ⟨phase k,e.1,?_⟩
  have g : (label k).testBit 0≠bit (phase k) := by
    by_cases b : k=0
    · subst k;decide
    rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with r|r|r <;>
      simp only [label,phase,if_neg b,r] <;> decide
  rw [←e.2,Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at g
  exact g

theorem unique {x : Row} {a b : Int} (e : Boundary x a) (h : Boundary x b) : a=b := by
  obtain ⟨p,u,v⟩ := e
  obtain ⟨q,g,r⟩ := h
  have s (i : Int) : bit (p+(i-a))=bit (q+(i-b)) := by
    let z := (i-min a b)%143+min a b-143
    rw [same (i:=p+(i-a)) (j:=p+(z-a)) (by unfold z;omega),
      same (i:=q+(i-b)) (j:=q+(z-b)) (by unfold z;omega),
      ←u z (by unfold z;omega),←g z (by unfold z;omega)]
  rcases Int.lt_trichotomy a b with f|f|f
  · exact False.elim (v (by rw [g _ f,←s,Int.sub_self,Int.add_zero]))
  · exact f
  exact False.elim (r (by rw [u _ f,s,Int.sub_self,Int.add_zero]))

theorem exact {x : Row} {a : Int} {k : Nat} (h : Edge x a (phase k) (label k)) :
    trigger x ↔ k=0 := by
  constructor
  · rintro ⟨j,r,s⟩
    rw [unique r (boundary h),h.2] at s
    unfold label at s
    repeat' first | split at s | omega
  rintro rfl
  exact ⟨a,boundary h,h.2⟩

end Rim

namespace Prefix
open Center.Reverse (word)
open Back (ahead)
open Rounds (packed)

theorem arrived (n : Nat) (v : Bool) :
    Rim.Edge (Copy.board n [v]) (site n+6) 53 42 := by
  have h := Rounds.initial n (Copy.fuel [v])
  constructor
  · intro i hi
    by_cases z : i<site n
    · rw [(Copy.ready n [v]).1 i z]
      congr 1
      omega
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
    have a : ∀ b : Bool, ∀ i : Fin 6,
        (Copy.fuel [b]).testBit i.val=bit (47+↑i.val) := by decide +kernel
    have f := a v ⟨k,by omega⟩
    dsimp only at f
    rw [Copy.board,h k,f]
    congr 1
    omega
  rw [Copy.board,show site n+6=site n+↑(6:Nat) by omega,packed (h.higher 6)]
  cases v <;> decide +kernel

theorem boundary (t : Nat) (v : Bool) {u : Nat} (b : u≤t) :
    Rim.Edge (run (row t [v]) u) (ahead t+6-Rim.offset (t-u))
      (Rim.phase (t-u)) (Rim.label (t-u)) := by
  apply Rim.earlier
  rw [←run_add,Nat.add_sub_of_le b,endPoint]
  exact arrived _ _

theorem entry (t : Nat) (v : Bool) {u : Nat} (b : u≤t) :
    Rim.trigger (run (code.row (tape t v)) u) ↔ u=t := by
  rw [placed,Rim.exact (boundary t v b)]
  omega

end Prefix
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
