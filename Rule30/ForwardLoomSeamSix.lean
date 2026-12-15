import Rule30.ForwardLoomSeamReader

/-! Tick six distinguishes a new true frame from the start of
the perpetual clock. That distinction survives on a second ray. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def testSite (s : Nat) (u : Word) : Int := ↑s-(↑(20*u.length : Nat)+6)
def outside (x : Row) (s : Nat) (u : Word) :=
  probe x s u && (x (testSite s u) ^^ seen u [] s (testSite s u))

theorem sameEast (v w : Word) (x : Nat) :
    East (cell v x) (cell w x) 0 := by
  intro i h
  rw [cell,cell,build,build,if_neg (by omega),if_neg (by omega)]

theorem cutSix (x : Nat) (g : x.testBit 0=false) (s : Word) :
    run (cell (op 5++s) x) 6=cell s (act 5 x) := by
  have bit (c : Bool) (t : Word) (y : Nat) (h : c=false → y.testBit 0=false) :
      run (cell (c::t) y) 1=cell t (tick c y) := Watched.Control.one _ _ _ h
  change run (cell (false::true::true::true::true::true::s) x) (1+1+1+1+1+1)=_
  rw [run_add,run_add _ (1+1+1+1),run_add _ (1+1+1),run_add _ (1+1),
    run_add _ 1,bit _ _ _ (fun _ => g),bit _ _ _ (by simp),bit _ _ _ (by simp),
    bit _ _ _ (by simp),bit _ _ _ (by simp),bit _ _ _ (by simp)]
  rfl

theorem tailAt (x : Nat) (w : Word) (e : arg w=true) :
    ∃s, machine w x=cell (op 5++s) x ∧ tape s 0=true := by
  cases w with
  | nil => exact ⟨true::true::(op 3++op 3++op 3),rfl,rfl⟩
  | cons b w =>
    have a : b=true := e
    subst b
    exact ⟨true::true::(op 3++op 3++op 3++script w),rfl,rfl⟩

theorem flat {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
    (v : Word) (e : arg v=true) {s : Nat} (l : 20*u.length+6≤s) :
    seen u v s (testSite s u)=seen u [] s (testSite s u) := by
  obtain ⟨r,g,f⟩ := h.station
  obtain ⟨a,i,j⟩ := tailAt r v e
  obtain ⟨b,k,t⟩ := tailAt r [] rfl
  have w := ((sameEast a b (act 5 r)).flight (s-(20*u.length+6))).2
  have p : cell a (act 5 r) 0=cell b (act 5 r) 0 := j.trans t.symm
  have m := w.mpr p
  have z : 0+↑(s-(20*u.length+6) : Nat)=testSite s u := by unfold testSite;omega
  rw [z,←cutSix r g.bits.1,←cutSix r g.bits.1,←i,←k,←(f v).eq,←(f []).eq,
    ←run_add,←run_add,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le l] at m
  exact m

theorem Prefix.openSlot {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
    (v : Word) {s : Nat} (l : 20*u.length+6≤s) :
    outside (seen u v s) s u=false := by
  rw [outside,h.readBit v (by unfold readTime;omega)]
  cases e : arg v
  · rfl
  rw [flat h v e l];simp

end Rule30.ForwardLoom.Seam
