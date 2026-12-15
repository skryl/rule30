import Rule30.TwoSixValveMuxFlow
import Rule30.TwoSixValveLoaderRun

/-!
The stationary input is sufficient. After discovery of the
protected rays, prepare a phase reference serially while the
last three sentinel rays are being located. The first pulse
starts execution directly with that same reference.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Ray (Table)
open Rail (key tape arity program source)
open Log (Entry)

variable {m : Nat}

def Start (s : Board) (w : List Bool) (a : Entry m) (u : Pipe.Unit m) :=
  let i := w.length-3
  ∃ z r, Scout.Found s w.length z ∧ Boot.Prepared s (tape w) i z r ∧
    ∃ t, Boot.First (Boot.sync s z r w i) t ∧
      u=⟨⟨i,r,z.now+t⟩,a.1,a.1.val+1,a.2.length⟩

inductive Run (s : Board) (w : List Bool) (p : Table m) (a : Entry m) :
    Nat → Pipe.Unit m → Prop where
  | initial {u : Pipe.Unit m} : Start s w a u → Run s w p a 0 u
  | more {n : Nat} {u v : Pipe.Unit m} :
      Run s w p a n u → Dispatch s p u v → Run s w p a (n+1) v

variable {s : Board} {P : Table m} {c : Ray.State m} {u v : Pipe.Unit m} {n : Nat}

theorem Start.forward (h : Calibrated s) (g : Scout.Prime s P c u) :
    ∃ v, Start s (Log.input P c) (Finite.initial c) v ∧ Related s u v := by
  obtain ⟨r,l,z,f,p,t,y,e⟩ := Clock.start h g
  have a := (Finite.record P c 0).2.2.2
  change (Finite.initial c).2.length=c.x+c.y+1 at a
  obtain ⟨_,_,_,_,_,rfl⟩ := g
  exact ⟨_,⟨z,r,f,p,t,y,rfl⟩,⟨rfl,e,l⟩,rfl,rfl,a.symm⟩

theorem Start.back (h : Calibrated s) (g : Start s (Log.input P c) (Finite.initial c) v) :
    ∃ u, Scout.Prime s P c u ∧ Related s u v := by
  obtain ⟨z,r,f,p,t,y,rfl⟩ := g
  let w := Log.input P c
  let i := w.length-3
  have b : w.length=i+3 := by unfold i w;rw [Log.input,Log.size];omega
  have d : i≤t := by
    by_cases l : t<i
    · exact False.elim (Bool.noConfusion (y.1.symm.trans (before l)))
    omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le d
  rw [Nat.add_comm] at e
  subst t
  have x := (Boot.first h f b p k).mp y
  have a := (Finite.record P c 0).2.2.2
  change (Finite.initial c).2.length=c.x+c.y+1 at a
  refine ⟨_,⟨z,f,k,x.1,x.2,rfl⟩,⟨rfl,Nat.add_assoc _ _ _,?_⟩,rfl,rfl,a.symm⟩
  have pos : 0<i := by
    unfold i w
    rw [Log.input,Log.size,Log.header_length]
    simp only [Log.raw,List.length_append,Log.labels,List.length_replicate]
    omega
  refine ⟨pos,z.now+k,rfl,?_,Boot.resync h f b p k x.1⟩
  intro j l
  simp only [Scout.fire] at l ⊢
  rw [if_pos l,f.signal h _ _ (by omega)]
  rfl

theorem Run.forward (h : Calibrated s) (g : Scout.Reach s P c n u) :
    ∃ v, Run s (Log.input P c) P (Finite.initial c) n v ∧ Related s u v := by
  induction g with
  | initial t =>
    obtain ⟨_,e,q⟩ := Start.forward h t
    exact ⟨_,.initial e,q⟩
  | more _ t ih =>
    obtain ⟨_,e,l⟩ := ih
    obtain ⟨_,a,v⟩ := Dispatch.forward h l t
    exact ⟨_,.more e a,v⟩

theorem Run.back (h : Calibrated s) (g : Run s (Log.input P c) P (Finite.initial c) n v) :
    ∃ u, Scout.Reach s P c n u ∧ Related s u v := by
  induction g with
  | initial t =>
    obtain ⟨_,e,q⟩ := Start.back h t
    exact ⟨_,.initial e,q⟩
  | more _ t ih =>
    obtain ⟨_,e,l⟩ := ih
    obtain ⟨_,a,v⟩ := Dispatch.back h l t
    exact ⟨_,.more e a,v⟩

end Rule30.Two.Six.Valve.Mux
