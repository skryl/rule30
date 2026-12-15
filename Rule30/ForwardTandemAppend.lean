import Rule30.ForwardTandemRear

/-!
The main anchor can stay parked while the other cursor drives
an append. Afterward the new first one is at the same ray or
farther left. Even an append to an empty survivor therefore
requires no backward motion on either coordinate.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (panel body limit)
open Pulse (Word)
open CTS (Program)

def level (n : Nat) (w : Word) := if w.head?=some true then 3*n+3 else 3*n+1

def Add (L : Film) (a c : Cursor) (v : Word) (b d : Cursor) :=
  Emit L v c a.time d b.time ∧ Find (L b.time) a.ray b.ray

structure Docked (p : Program) (L : Film) (a c : Cursor) (n : Nat) (w : Word) : Prop where
  front : Aligned p L a (opening n w)
  rear : Aligned p L c (terminal (limit (3*n) w))

variable {L : Film} {p : Program} {a b c d b' d' : Cursor} {n : Nat} {w v : Word}

theorem Add.unique (h : Add L a c v b d) (g : Add L a c v b' d') : b=b' ∧ d=d' := by
  obtain ⟨rfl,e⟩ := h.1.unique g.1
  have y := h.2
  have z := g.2
  cases b;cases b'
  dsimp only at e
  subst e
  exact ⟨(Cursor.mk.injEq ..).mpr ⟨rfl,y.unique z⟩,rfl⟩

theorem Add.forward (h : Add L a c v b d) (e : c.ray< -2) :
    a.time≤b.time ∧ b.ray≤a.ray ∧ c.time≤d.time ∧ d.ray≤c.ray ∧
      b.time-a.time≤d.time-c.time := by
  obtain ⟨i,j,k,l⟩ := h.1.forward e
  exact ⟨k,h.2.bounds.1,i,j,l⟩

theorem headRay (p : Program) (n : Nat) (w : Word) :
    High ((panel p).stream (opening n w)) ((panel p).tap (level n w)) := by
  cases w with
  | nil =>
    rw [opening,Queue.vacant,Queue.repeated]
    simpa [level] using top p (3*n+1) 0
  | cons b w =>
    cases b with
    | false =>
      rw [opening,Queue.pause]
      exact top p _ _
    | true =>
      rw [opening,show 2^(3*n)=Queue.skip (3*n) true from rfl,Queue.pop,Queue.formula,
        ←Queue.twice w]
      exact top p _ _

theorem lower (p : Program) (n : Nat) (w v : Word) :
    (panel p).tap (level n (w++v))≤(panel p).tap (level n w) := by
  have e : level n w≤level n (w++v) := by
    cases w with
    | nil => simp [level];split <;> omega
    | cons b w => simp [level]
  rcases Nat.eq_or_lt_of_le e with u|u
  · rw [u];exact Int.le_refl _
  exact Int.le_of_lt ((panel p).decreasing u)

theorem added (n : Nat) (w v : Word) :
    opening n w+2^(limit (3*n) w)*body v=opening n (w++v) := by
  rw [opening,opening,Queue.added]
  omega

theorem Docked.append (h : Docked p L a c n w) (v : Word) :
    ∃ b d, Add L a c v b d ∧ Docked p L b d n (w++v) := by
  let t := 2^(limit (3*n) w)*body v
  let r := (panel p).tap (level n (w++v))
  let b : Cursor := ⟨a.time+t,r⟩
  obtain ⟨d,f,g⟩ := h.rear.emit v a.time
  have z : opening n w+t=opening n (w++v) := added n w v
  have m : ∀ k, L (b.time+k)=(panel p).stream (opening n (w++v)+k) := by
    intro k
    change L (a.time+t+k)=_
    rw [Nat.add_assoc,h.front.future,←Nat.add_assoc,z]
  have u : High (L b.time) r := by
    rw [show L b.time=(panel p).stream (opening n (w++v)) from m 0]
    exact headRay ..
  have y : a.ray=(panel p).tap (level n w) := by
    have k := h.front.high
    rw [h.front.now] at k
    exact k.unique (headRay ..)
  have a' : r≤a.ray := y.symm ▸ lower p n w v
  have e : limit (limit (3*n) w) v=limit (3*n) (w++v) := by
    simp only [limit,List.length_append];omega
  rw [e] at g
  exact ⟨b,d,⟨f,u.find a' h.front.high.1⟩,
    ⟨Nat.add_pos_left (Queue.range ..).1 _,m,u⟩,g⟩

theorem Docked.drop {u : Bool} (h : Docked p L a c n (u::w)) :
    ∃ b, Read L a (some u) b ∧ Docked p L b c (n+1) w := by
  obtain ⟨b,f,g⟩ := pop h.front
  have z := h.rear
  rw [Queue.consLimit,←Nat.mul_succ] at z
  exact ⟨b,f,g,z⟩

end Rule30.ForwardTandem
