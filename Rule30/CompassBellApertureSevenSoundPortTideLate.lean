import Rule30.CompassBellApertureSevenSoundPortTide

/-!
The western witness rejects the deletion test. Nevertheless whole
flag packets at unrelated ages produce both responses. This gives
arbitrarily late false positives on each instrumented moving ray
even for a single clock with an input-dependent sender.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Flare.Focus
open Pulse (Word)

variable {p : Plan.Target} {w : Word} {i m : Nat} {c : Clock}

theorem misplaced (g : Installed p w c) {u : Word}
    (a : c.E+m=Queue.launch (address i) u) (k : Nat)
    (t : Chorus.Route c (rules p w) k m) :
    k=command i ∧ m=age p w (command i) ∧ tape p w (command i)=u := by
  obtain ⟨h,y⟩ := t.age g.loaded g.starts
  have f := (Path.reaches h).2
  rw [←g.starts,←y] at f
  obtain ⟨j,z⟩ := (c.parsed f ..).mp ((c.parsed a ..).mpr ⟨rfl,rfl⟩)
  have b : k=command i := by unfold address at j;omega
  subst k
  exact ⟨rfl,y,z.symm⟩

theorem shortCopy (g : Installed p w c) (l : Local c i) (r : Returns c i)
    (a : Active p w i) :
    let n := age p w (command i)
    ∃m<n,(∀k,¬Chorus.Route c (rules p w) k m) ∧
      m%13=n%13 ∧ Pulse (run c.x (c.P*m)) (spot c i m) ∧
      ¬Rejoin (run c.x (c.P*m)) (spot c i m) (lag c i) ∧
      Pulse (run c.x (c.P*n)) (spot c i n) ∧
      Rejoin (run c.x (c.P*n)) (spot c i n) (lag c i) := by
  have d : p.prog.size≤i := Nat.le_of_not_gt fun f=>idle p w f a
  have b : c.E≤fake i := by
    rw [g.starts]
    refine Nat.le_trans (Queue.range 0 (key p)).2 (Nat.le_trans (Nat.pow_le_pow_right
      (by decide : 0<2) (show Queue.limit 0 (key p)≤address i by
        rw [Queue.limit,key,List.length_append,List.length_replicate,show [true,false,true].length=3 from rfl]
        have := p.prog.positive;unfold build address command;omega)) ?_)
    rw [fake,Queue.formula,Nat.mul_succ]
    omega
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨v,u⟩ := signal p w i a
  have h : tape p w (command i)≠[] := by rw [u];exact List.cons_ne_nil _ _
  have q := g.ageAt h
  rw [u] at q
  obtain ⟨f,y,z,good,bad⟩ := collision l r (i:=i) (v:=v) e.symm q
  refine ⟨m,f,?_,?_,z,bad,y,good⟩
  · intro k t
    exact (Nat.ne_of_lt f) (misplaced g (i:=i) (u:=cut) e.symm k t).2.1
  have s := Tide.phase i
  rw [e,g.starts,Nat.add_mod,baseline] at s
  rw [phaseLock p w _ h]
  omega

theorem fakes (g : Installed p w c) (l : Local c i) (r : Returns c i)
    (b : Nat) :
    ∃m>b,(∀k,¬Chorus.Route c (rules p w) k m) ∧ m%13=3 ∧
      Pulse (run c.x (c.P*m)) (spot c i m) ∧
      Rejoin (run c.x (c.P*m)) (spot c i m) (lag c i) := by
  let K := c.E+b+age p w (command i)
  let v := render (Siren.train (K+1))
  let A := Queue.launch (address i) (crest++v)
  have u : K<A := by
    have a := Queue.added (address i) (crest++render (Siren.train K)) flag
    have y : A=Queue.launch (address i) ((crest++render (Siren.train K))++flag) := by
      unfold A v
      rw [Siren.rear,join,←List.append_assoc]
      rfl
    rw [y,a]
    have z : K<Queue.limit (address i) (crest++render (Siren.train K)) := by
      rw [Queue.limit,List.length_append,size,Siren.train,List.length_replicate]
      have h : 0 < address i := by unfold address command;omega
      omega
    have w' := Nat.lt_trans z Nat.lt_two_pow_self
    have x := Nat.mul_le_mul_left (2^Queue.limit (address i) (crest++render (Siren.train K)))
      (by decide +kernel : 1≤Queue.body flag)
    rw [Nat.mul_one] at x
    omega
  obtain ⟨m,a⟩ := Nat.exists_eq_add_of_le (show c.E≤A by unfold K at u;omega)
  have f : b<m ∧ age p w (command i)<m := by unfold K at u;omega
  have h : High (run c.x (c.P*m)) (spot c i m) := l m true v a.symm
  refine ⟨m,f.1,?_,?_,h.pulse,r _ v a.symm⟩
  · intro j t
    exact (Nat.ne_of_gt f.2) (misplaced g (i:=i) (u:=crest++v) a.symm j t).2.1
  have y : A%13=4 := locked i _ (neutral (none::Siren.train (K+1)))
  rw [a,g.starts,Nat.add_mod,baseline] at y
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
