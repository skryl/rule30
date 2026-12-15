import Rule30.TransitBracketWords

/-!
All marked programs on Queue, Ring and Bell have a forbidden range
of rational speeds. Every nonconstant empty-tape problem has such
a range too.
-/
namespace Rule30.Transit.Bracket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (Target)
open CTS (Program)

namespace Binary

def setup (p : Program) : Bracket.Plan Word where
  seed := (Queue.panel p).e.seed
  edge := ⟨0,(Queue.panel p).e.start⟩
  age := Queue.stamp p
  row := (Queue.code p).row
  prepared := by intro w;rw [Queue.encoded,Queue.prepared]
  positive := Bracket.stops p

theorem spaced (p : Program) : (setup p).Spaced (2*(Queue.panel p).P) := by
  let n := (Queue.panel p).P
  have a : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) (Queue.timely (Queue.data p))
  have g (w : Word) : (setup p).age w=n+1+(2*n)*(Queue.body w/2) := by
    change Queue.stamp p w=_
    rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.mul_add,
      Nat.mul_one,Nat.mul_comm 2 n,Nat.mul_assoc,Queue.twice]
    unfold n;omega
  have h : (setup p).age []=n+1 := by rw [g];simp [Queue.body]
  constructor
  · intro w
    rw [h,g w]
    omega
  · intro w
    have b : w.length≤Queue.body w := by
      induction w with
      | nil => decide
      | cons b v ih => rw [List.length_cons,Queue.body];omega
    change w.length≤Queue.stamp p w
    have f := Nat.le_mul_of_pos_left (Queue.body w+1) a
    rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul]
    unfold n at f;omega
  intro w
  rw [h,g w,Nat.add_mul_mod_self_left]

end Binary

namespace Hex

theorem spaced : board.Spaced 64 := by
  have g (w : Word) : board.age w=32*(Ring.body w+1)+1 := rfl
  constructor
  · intro w
    have := Ring.shape w
    rw [g,g w,show Ring.body []=12 by rfl]
    omega
  · intro w
    have b : w.length≤Ring.body w := by
      induction w with
      | nil => decide
      | cons b v ih =>
        have := Ring.digits b v.head?
        rw [List.length_cons,Ring.body]
        omega
    rw [g];omega
  intro w
  have := (Ring.shape w).2
  rw [g w,g [],show Ring.body []=12 by rfl]
  omega

end Hex

namespace Chime

def setup (p : Target) (z : Nat) : Bracket.Plan Word where
  seed := HeadPilot.seed
  edge := ⟨0,HeadPilot.leftmost⟩
  age := fun w => 32*(Bell.body p z 0 w+1)+1
  row := (Bell.code p z).row
  prepared := by
    intro w
    rw [Bell.encoded,Bell.row,HeadPilot.live,Bell.launch,Bell.unit,
      Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
  positive := Queue.Filter.Mark p

theorem spaced (p : Target) (z : Nat) : (setup p z).Spaced 64 := by
  have g (w : Word) : (setup p z).age w=32*(Bell.body p z 0 w+1)+1 := rfl
  constructor
  · intro w
    have := Bell.shape p z 0 w
    rw [g,g w,show Bell.body p z 0 []=Bell.terminal z from rfl]
    omega
  · intro w
    have b (j : Nat) : w.length≤Bell.body p z j w := by
      induction w generalizing j with
      | nil => exact Nat.zero_le _
      | cons b v ih =>
        have := ih (j+1)
        have := (Bell.shape p z (j+1) v).1
        rw [Bell.terminal] at this
        rw [List.length_cons,Bell.body]
        omega
    rw [g];have := b 0;omega
  intro w
  have := (Bell.shape p z 0 w).2
  have := (Bell.shape p z 0 []).2
  rw [g w,g []]
  omega

end Chime

theorem marked (p : Target) (z : Nat) :
    ∃ L, ∀ m, m ∣ 2*(Queue.panel p.prog).P → m ∣ 64 →
      ((Binary.setup p.prog).marked p).bracket m L ∧
      (Hex.board.marked p).bracket m L ∧ (Chime.setup p z).bracket m L := by
  obtain ⟨a,h⟩ := (Binary.spaced p.prog).marked p
  obtain ⟨b,g⟩ := Hex.spaced.marked p
  obtain ⟨c,e⟩ := (Chime.spaced p z).marked p
  have widen {f : Bracket.Plan Word} {m n : Nat} (u : f.bracket m n)
      (l : n≤a+b+c) : f.bracket m (a+b+c) := by
    obtain ⟨x,y,z,u,v,w,d,k,j,s,t⟩ := u
    exact ⟨x,y,z,u,v,w,d,k,by omega,s,t⟩
  refine ⟨a+b+c,?_⟩
  intro m d r
  exact ⟨widen (h m d) (by omega),widen (g m r) (by omega),widen (e m r) (by omega)⟩

end Rule30.Transit.Bracket
