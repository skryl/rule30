import Rule30.ForwardTandemRead

/-!
A second cursor remains at successive powers of eight. For each
literal appendant bit it advances by three records. During the
first, advance the main cursor on two or three strobes in four.
During the other two keep the main cursor still. This transfers
the entire append delay with no numerical measurement of a gap.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (body limit)
open Pulse (Word)
open CTS (Program)

inductive Emit (L : Film) : Word → Cursor → Nat → Cursor → Nat → Prop
  | done {a t} : Emit L [] a t a t
  | bit {b w a t c u d e f v i j k} :
      Link L (some b) a t c u i → Hop L c d j → Hop L d e k →
      Emit L w e u f v → Emit L (b::w) a t f v

variable {L : Film} {p : Program} {a c d : Cursor} {t u v k : Nat} {w : Word}

theorem Emit.unique (h : Emit L w a t c u) (g : Emit L w a t d v) : c=d ∧ u=v := by
  induction h generalizing d v with
  | done => cases g;exact ⟨rfl,rfl⟩
  | bit f z l _ ih =>
    cases g with
    | bit f' z' l' h' =>
      obtain ⟨rfl,rfl,_⟩ := f.unique f'
      obtain rfl := (z.unique z').1
      obtain rfl := (l.unique l').1
      exact ih h'

theorem Emit.forward (h : Emit L w a t c u) (e : a.ray< -2) :
    a.time≤c.time ∧ c.ray≤a.ray ∧ t≤u ∧ u-t≤c.time-a.time := by
  induction h with
  | done => omega
  | bit f z l _ ih =>
    have a := f.forward e
    have b := Link.forward z (by omega)
    have c := Link.forward l (by omega)
    have d := ih (by omega)
    omega

theorem ratio (k t s : Nat) (b : Bool) :
    (walk (some b) ⟨s,t,0⟩ (terminal k)).follow=t+2^k*(4+2*b.toNat) := by
  rw [terminal,Nat.pow_add,show 2^k*2^3=4*(2^k*2) by omega,transfer]
  cases b <;> simp [degree,Bool.toNat] <;> omega

theorem Aligned.write (h : Aligned p L a (terminal k)) (b : Bool) (t : Nat) :
    ∃ c i, Link L (some b) a t c (t+2^k*(4+2*b.toNat)) i ∧
      Aligned p L c (terminal (k+1)) := by
  obtain ⟨c,g,y⟩ := h.link (by simp [terminal] : terminal k=2^(k+3)*(2*0+1)) (some b) t
  rw [show 2^(k+3)=terminal k from rfl,ratio] at g
  have z : terminal k+2^(k+3)=terminal (k+1) := by
    rw [terminal,Queue.repeated,terminal]
  rw [z] at y
  exact ⟨c,_,g,y⟩

theorem Aligned.emit (h : Aligned p L a (terminal k)) (w : Word) (t : Nat) :
    ∃ c, Emit L w a t c (t+2^k*body w) ∧ Aligned p L c (terminal (limit k w)) := by
  induction w generalizing a k t with
  | nil =>
    rw [body,Nat.mul_zero,Nat.add_zero,show limit k []=k by simp [limit]]
    exact ⟨a,.done,h⟩
  | cons b w ih =>
    obtain ⟨c,i,f,u⟩ := h.write b t
    obtain ⟨d,j,g⟩ := u.power
    obtain ⟨e,l,r⟩ := g.power
    have v : Aligned p L e (terminal (k+3)) := r
    obtain ⟨y,o,z⟩ := ih v (t+2^k*(4+2*b.toNat))
    rw [Queue.consLimit,body,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc (2^k) 8,
      show 2^k*8=2^(k+3) from (Nat.pow_add 2 k 3).symm]
    exact ⟨y,.bit f j l o,z⟩

end Rule30.ForwardTandem
