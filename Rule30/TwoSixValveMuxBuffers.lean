import Rule30.TwoSixValveMuxRun

/-!
A writer can reset the operand, alarm and stationary-echo
delay lines at the start of its current request. Even if the
scout is far ahead, no future request needs early buffering.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board)
open Pipe (Port)
open Scout (Found Line Listen)
open Arithmetic (Tape)

def Armed (s : Board) (v : Port) (z : Line) (b : Nat) :=
  Found s (v.width+3) z ∧ z.now≤b ∧ b+v.width≤v.now

variable {m : Nat} {s : Board} {u v : Port} {z : Line} {d lag b i : Nat}

theorem Armed.listens (e : Armed s v z b) : Listen s v z :=
  ⟨e.1,by obtain ⟨_,x,y⟩ := e;omega⟩

theorem Armed.delay (e : Armed s v z b) (x : Tape) (l : i≤v.width) :
    Pipe.shift x b i (v.now-b)=Pipe.shift x z.now i (v.now-z.now) := by
  have a := e.2.2
  have h := Pipe.armed_late x b i (v.now-i) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  exact h.trans (e.listens.shift x l).symm

theorem Armed.raw (e : Armed s v z b) (j : Nat) :
    Scout.raw s v z j=Pipe.shift (Pipe.live s (z.sites j)) b v.width (v.now-b) :=
  (e.delay _ (Nat.le_refl _)).symm

theorem Armed.echo (e : Armed s v z b) (j : Int) (k : Nat) :
    Scout.echo s v z j k=Pipe.shift (Pipe.live s (j-↑k)) b (v.width-k) (v.now-b) :=
  (e.delay _ (Nat.sub_le ..)).symm

theorem Write.armed (e : Write s u lag d v) :
    ∃ z, Armed s v z (max (u.now+lag) z.now) ∧ v.width=u.width+3 := by
  obtain ⟨z,f,n,y,rfl⟩ := e
  have t : u.width≤n := by
    by_cases l : n<u.width
    · exact False.elim (Bool.noConfusion (y.1.symm.trans (before l)))
    omega
  exact ⟨z,⟨f,Nat.le_max_right _ _,by simp only;omega⟩,rfl⟩

theorem Start.armed {w : List Bool} {a : Log.Entry m} {q : Pipe.Unit m}
    (e : Start s w a q) (l : 3≤w.length) :
    ∃ z, Armed s q.port z z.now := by
  obtain ⟨z,r,f,_,t,y,rfl⟩ := e
  have u : w.length-3≤t := by
    by_cases k : t<w.length-3
    · exact False.elim (Bool.noConfusion (y.1.symm.trans (before k)))
    omega
  refine ⟨z,?_,Nat.le_refl _,Nat.add_le_add_left u _⟩
  simp only [Nat.sub_add_cancel l]
  exact f

end Rule30.Two.Six.Valve.Mux
