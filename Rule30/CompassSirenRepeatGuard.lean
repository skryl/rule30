import Rule30.CompassSirenRepeatResult

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

/-- A second delay on the very same ray rejects an empty final visit.
This removes the nonterminal Event test used by Live. -/
def Guard (q : Panel) (j e : Nat) :=
  e<32 ∧ sample q j e=true ∧ sample q j (e+28)=true

theorem protect (q : Panel) (j : Nat) : ∃ e, Guard q j e := by
  have a : ∃ n<16, sample q j n=sample q j (n+4) := by
    by_cases h : ∃ n<16, sample q j n=sample q j (n+4)
    · exact h
    have f (n : Nat) (l : n<16) : sample q j (n+4)= !sample q j n :=
      Bool.eq_not_of_ne fun g => h ⟨n,l,g.symm⟩
    have r (i : Nat) (l : i<12) : sample q j (i+8)=sample q j i := by
      rw [show i+8=i+4+4 from rfl,f (i+4) (by omega),f i (by omega),Bool.not_not]
    have z : sample q j 16=sample q j 0 := (r 8 (by decide)).trans (r 0 (by decide))
    have b : sample q j 16= !sample q j 0 := flip q j 0
    rw [z] at b
    cases v : sample q j 0 <;> simp [v] at b
  obtain ⟨n,i,g⟩ := a
  have w : ∃ e, e<32 ∧ sample q j e=true ∧ sample q j (e+4)=true := by
    cases b : sample q j n with
    | true => exact ⟨n,by omega,b,g.symm.trans b⟩
    | false =>
      refine ⟨n+16,by omega,?_,?_⟩
      · rw [flip,b];rfl
      rw [show n+16+4=n+4+16 by omega,flip,←g,b];rfl
  obtain ⟨e,l,c,d⟩ := w
  have y (n : Nat) : sample q j (n+32)=sample q j n := cycle32 q j n 1
  by_cases k : e<28
  · exact ⟨e+4,by omega,d,by rw [show e+4+28=e+32 by omega,y,c]⟩
  refine ⟨e-28,by omega,?_,by rw [Nat.sub_add_cancel (by omega),c]⟩
  rw [←y,show e-28+32=e+4 by omega,d]

variable {p : Target} {w : Word} {m s d e k : Nat}

theorem guardBit {q : Panel} {j : Nat} (b : Guard q j e) (k : Nat) :
    q.after (q.deck j []) (delay j e (k+1)) (q.tap (j+4))=true := by
  rw [Queue.Panel.after,Queue.Panel.deck,q.offset,Queue.formula,delay,←Nat.mul_add]
  change q.stream (2^j*(1+(e+32*(k+1)))) (q.tap (j+4))=true
  rw [show 1+(e+32*(k+1))=5+(e+28+32*k) by omega]
  exact (cycle32 q j (e+28) k).trans b.2.2

theorem passes {q : Panel} {j : Nat} (b : Guard q j e) (k : Nat) (u : Word) :
    q.after (q.deck j (flag++u)) (delay j e k) (q.tap (j+4))=false := by
  rw [Queue.Panel.after,Queue.Panel.deck,q.offset,Queue.formula,delay,←Nat.mul_add,Queue.append]
  change q.stream (2^j*(2484+4096*body u+1+(e+32*k))) (q.tap (j+4))=false
  rw [show 2484+4096*body u+1+(e+32*k)=5+(e+16+32*(77+128*body u+k)) by omega]
  exact (cycle32 q j (e+16) _).trans (by rw [flip,b.2.1];rfl)

theorem present (a : At p w m s) (z : m%4=0) (b : Guard (board p) (3*m) e)
    (v : Low p w m (date p s (3*m) e (k+1))) : Live p w m s := by
  apply qualify a z
  intro h
  have g := (Retry.age a).1
  rw [h] at g
  change frame (input p w) (s+scale p*delay (3*m) e (k+1)) (ray p m)=false at v
  rw [Ruler.add,g] at v
  have u := (guardBit b k).symm.trans v
  contradiction

theorem confirm (a : At p w m s) (z : m%4=0)
    (b : Guard (board p) (3*m) e) (r : Ready (board p) (3*m) d) (k i : Nat) :
    (Low p w m (date p s (3*m) e (k+1)) ∧ Low p w m (date p s (3*m) d i)) ↔
      Blink (board p) (frame (input p w) s) := by
  constructor
  · exact fun h => (read (present a z b h.1) r i).mp h.2
  intro h
  obtain ⟨l,f⟩ := (slot p _ _ (sound (ready p w) a).2).mp h
  obtain ⟨v,u⟩ := aligned p w m l f
  have g := (Retry.age a).1
  rw [u] at g
  have t := qualify a z (by rw [u];exact List.cons_ne_nil _ _)
  refine ⟨?_,(read t r i).mpr h⟩
  change frame (input p w) (s+scale p*delay (3*m) e (k+1)) (ray p m)=false
  rw [Ruler.add,g]
  exact passes b _ v

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
