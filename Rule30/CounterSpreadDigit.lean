import Rule30.CounterSpreadIdentity
import Rule30.CounterSpreadLiteral

/-!
Every higher stored digit makes a fresh write in each half-period.
The two actual storage sites need not be at the same distance from
the moving edge. Both have a zero middle input when the write happens.
-/
namespace Rule30.CounterSpread
open Carrier Clock Counter

variable {x y : Row} {i : Int} {t s p j k : Nat}

structure Write (x y : Row) (j k : Nat) (w : Nat) : Prop where
  before : ray x w j=ray y w k
  left : ray x w (j-1:Int)=false
  right : ray y w (k-1:Int)=false
  signals : drive x j w ≠ drive y k w
  after : ray x (w+1) j ≠ ray y (w+1) k

theorem Fresh.gate (f : Fresh x y j k t) (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t) : Write x y j k t := by
  refine ⟨f.1,h.guard u,g.guard v,?_,f.2⟩
  intro e
  unfold drive at e
  apply f.2
  rw [advance,advance,h.guard u,g.guard v,e,f.1]

theorem Write.switch (w : Write x y j k t) (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t) :
    Write x y j k (t+p) ∧ ray x (t+p) j=(!ray x t j) := by
  refine ⟨Fresh.gate ?_ h g (by omega) (by omega),h.flip t u⟩
  constructor
  · rw [h.flip _ u,g.flip _ v,w.before]
  rw [show t+p+1=t+1+p by omega,h.flip _ (by omega),g.flip _ (by omega)]
  simpa using w.after

def Recurs (x y : Row) (p j k : Nat) (s : Nat) :=
  ∀ t ≥ s, ∃ w : Nat, t≤w ∧ w<t+p ∧ Write x y j k w ∧
    Write x y j k (w+p) ∧ ray x (w+p) j=(!ray x w j)

theorem actual (a : Root x) (b : Root y) (h : Tap x p j) (g : Tap y p k)
    (hp : 0<p) (f : Opposite x y i s) (l : i≤(j:Int)-1) :
    Recurs x y p j k (max s (max ((j-1)*p) ((k-1)*p))) := by
  intro t u
  have m : (j-1)*p≤t := by omega
  have n : (k-1)*p≤t := by omega
  obtain ⟨w,r,z,q⟩ := (change_iff a b h g hp m n).mpr
    (fun c => f t (by omega) (c.2 i l))
  have v := q.gate h g (by omega) (by omega)
  exact ⟨w,r,z,v,v.switch h g (by omega) (by omega)⟩

theorem inputs (m : Nat) (l : 1<m) :
    ∃ k, Tap two (2^m) k ∧
      Recurs one two (2^m) (tap m) k (max 14 (max (ready m) ((k-1)*2^m))) := by
  have hp := Nat.pow_pos (n:=m) (by decide : 0<2)
  obtain ⟨k,g⟩ := rootTwo.clocks hp
  have e := increasing l
  rw [second] at e
  exact ⟨k,g,actual root rootTwo (clock m) g hp opposite (by omega)⟩

theorem altered (a : Root x) (l : 0<i) : Root (Channel.flipAt x i) := by
  constructor
  · intro j hj
    simp [Channel.flipAt,show j≠i by omega,a.blank _ hj]
  simp [Channel.flipAt,show 0≠i by omega,a.high]

theorem generated (n m : Nat) (l : n<m) (r : ready n≤s) :
    let z := ray one s
    let y := Channel.flipAt z (tap n)
    ∃ k, Tap y (2^m) k ∧
      Recurs z y (2^m) (tap m) k (max (ready m) ((k-1)*2^m)) := by
  have hp := Nat.pow_pos (n:=m) (by decide : 0<2)
  have a := root.after s
  have b := altered a (show 0<(tap n:Int) by exact_mod_cast (clock n).pos)
  obtain ⟨k,g⟩ := b.clocks hp
  have f := increasing l
  have e := actual a b (later (clock m) s) g hp (edited n r) (by omega)
  rw [Nat.zero_max] at e
  exact ⟨k,g,e⟩

end Rule30.CounterSpread
