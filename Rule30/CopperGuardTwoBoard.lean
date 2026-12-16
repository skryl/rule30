import Rule30.CopperGuardTwoRead

/-!
A sender at the selected tap with a mounting rule depending only
on the common rank and date and the original physical starting row.
The sender leaves the selected tap and every site east of it intact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Ruler (frame)

def sender (k D : Nat) (v : Word) :=
  Copper.carrier prog k (q.P*Queue.launch 0 v+Copper.raw prog D)

def cut (k D : Nat) (v : Word) :=
  Copper.plug (q.deck 0 v) (q.tap k) (Copper.raw prog D)

theorem prepared (k D : Nat) (v : Word) :
    cut k D v=(sender k D v).deck 0 v := by
  let s := sender k D v
  let t := q.P*Queue.launch 0 v
  apply Copper.recoverWest (r:=q.tap k) (T:=Copper.raw prog D)
  · intro i h
    rw [cut,Copper.plug,Copper.upper _ _ _ _ i h]
    have e := s.preserved (Queue.launch 0 v) i h
    rw [show s.E=0 from rfl,Nat.zero_add] at e
    exact e.symm
  intro i h
  change frame (cut k D v) _ i=frame (frame s.u t) _ i
  rw [←Ruler.add,cut,Copper.plug,Copper.lower _ _ _ _ i h]
  exact (Copper.lower _ _ _ _ _ h).symm

theorem retained (k D : Nat) (v : Word) :
    Copper.Retains q k (cut k D v) (q.deck 0 v) := by
  intro t
  exact Ruler.same (Copper.upper _ _ _ _) t

theorem read (w : Word) (D : Nat) :
    let j := head w.length
    let k := rank w.length
    let x := cut k D (data w)
    let s := sender k D (data w)
    ∃ a, Reached s w a ∧
      q.after x a=s.deck j (output w) ∧
      q.after x (a+2^j) (q.tap k)=(!vote w) ∧
      q.after x (a+2^j+2^k) (q.tap k)=vote w := by
  let j := head w.length
  let k := rank w.length
  let x := cut k D (data w)
  let s := sender k D (data w)
  obtain ⟨a,l⟩ := reach s w ⟨rfl,rfl⟩
  have b : q.after x a=s.deck j (output w) := by
    unfold x;rw [prepared]
    exact l.2.1
  have c : q.after x (a+2^j) (q.tap k)=(!vote w) := by
    rw [q.plus,b]
    have z (i : Int) (h : q.tap k≤i) : s.deck j (output w) i=q.deck j (output w) i := by
      have f := s.preserved (Queue.launch j (output w)) i h
      rw [show s.E=0 from rfl,Nat.zero_add] at f
      exact f
    apply Eq.trans (Ruler.same z (q.P*2^j) _ (Int.le_refl _))
    obtain ⟨u,m⟩ := leading w
    rw [m]
    exact Copper.head _ _ _ _
  refine ⟨a,l,b,c,?_⟩
  have z (u : Nat) : q.after x u (q.tap k)=q.after (q.deck 0 (data w)) u (q.tap k) :=
    retained k D (data w) (q.P*u) _ (Int.le_refl _)
  rw [z,opposite,←z,c,Bool.not_not]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
