import Rule30.CopperDeep

/-! Every actual symbol and the end marker remain readable using
the original, unmodified Queue calibration, for both possible heads
and after the actual production. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue (Panel launch limit)
open Siren (probe changed flag)
open Ruler (frame)

def Tape (q : Panel) (x : Row) (j : Nat) (w : Word) :=
  ∀ u v, w=u++v → probe q x j u=v.head?

theorem readable {q : Panel} {x : Row} {j k : Nat} {w : Word}
    (a : limit j w+2≤k) (e : ∀ i, q.tap k≤i → x i=q.deck j w i) :
    Tape q x j w := by
  intro u v g
  subst w
  rw [←Siren.read q j u v]
  have m (d : Nat) (l : d≤2) :
      changed q x j u d=changed q (q.deck j (u++v)) j u d := by
    have c : limit j u+d≤k := by
      rw [limit,List.length_append] at a
      unfold limit;omega
    have z : q.tap k≤q.tap (limit j u+d) := by
      rcases Nat.eq_or_lt_of_le c with rfl|b
      · exact Int.le_refl _
      exact Int.le_of_lt (q.decreasing b)
    rw [changed,changed,e _ z]
  rw [Siren.probe,Siren.probe,m 1 (by decide),m 2 (by decide)]

theorem uniqueTape {q : Panel} {x : Row} {j : Nat} {u v : Word}
    (a : Tape q x j u) (b : Tape q x j v) : u=v := by
  have r (s l m : Word) (e : u=s++l) (f : v=s++m) : l=m := by
    induction l generalizing s m with
    | nil =>
      have z := (a _ _ e).symm.trans (b _ _ f)
      cases m
      · rfl
      contradiction
    | cons c l ih =>
      have z := (a _ _ e).symm.trans (b _ _ f)
      cases m with
      | nil => contradiction
      | cons d m =>
        obtain rfl := Option.some.inj z
        have y := ih (s++[c]) m (by simpa using e) (by simpa using f)
        rw [y]
  exact r [] u v rfl rfl

variable (p : Program) (j k : Nat) (u : Word) (D : Nat) (b : Bool)

theorem bodyRead (h : Queue.limit j (b::u)+2≤k) :
    Tape (Queue.panel p) (trialRow p j k u D b) j (b::u) := by
  apply readable h
  simpa only [Ruler.origin] using retained p j k u D b 0

theorem afterRead (h : Queue.limit (j+3) (u++Queue.production p j b)+2≤k) :
    let q := Queue.panel p
    Tape q (q.after (trialRow p j k u D b) (Queue.cost p j b u))
      (j+3) (u++Queue.production p j b) := by
  apply readable h
  intro i c
  have z := retained p j k u D b ((Queue.panel p).P*Queue.cost p j b u) i c
  change _=(Queue.panel p).after (Queue.install p j (b::u)) (Queue.cost p j b u) i at z
  rw [Queue.result] at z
  exact z

end Rule30.Copper
