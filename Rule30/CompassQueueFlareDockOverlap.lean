import Rule30.CompassQueueFlareDockCollision

/-! At fixed length, address and table, the normalized histories
of any given head value are nested time shifts on a single orbit.
In the first pass the ordering depends only on the consumed
prefix and suffix length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
open Pulse (Word)
open Plan (Target)
open Focus.Path (state elapsed live)
open Couple (period)

variable {p : Target} {w v : Word} {k n m : Nat}

theorem collapse (a : live p.prog w k) (e : elapsed p.prog w k=n)
    (b : live p.prog v k) (f : elapsed p.prog v k=m)
    (l : w.length=v.length)
    (g : (state p.prog w k).tape.head?=some true ↔ (state p.prog v k).tape.head?=some true)
    (h : m≤n) :
    run (board p w k n) (period p*(n-m))=board p v k m := by
  apply Collision.rewind (t:=period p*m) (Collision.bounded ..) (Collision.bounded ..)
  rw [←Nat.mul_add,Nat.sub_add_cancel h]
  exact (shared a e b f l).mpr g

variable (p : Target) (u z : Word)

theorem pass (w : Word) :
    live p.prog (u++w) u.length ∧
    elapsed p.prog (u++w) u.length=Focus.duration p.prog u w.length ∧
    (state p.prog (u++w) u.length).tape=w++Focus.batch p.prog 0 u := by
  refine ⟨?_,?_,?_⟩
  · intro i l e
    have a := Focus.complete p.prog ((u++w).take i) ((u++w).drop i)
    rw [List.take_append_drop,List.length_take,List.length_append,
      Nat.min_eq_left (by omega)] at a
    rw [CTS.halted,state,a,Focus.cfg] at e
    have h := congrArg List.length e
    rw [List.length_append,List.length_drop,List.length_append,List.length_nil] at h
    omega
  · rw [elapsed,state,Focus.complete]
    change launch (Focus.address u) (w++Focus.batch p.prog 0 u)-_=_
    rw [←Focus.stamp]
    omega
  rw [state,Focus.complete]
  rfl

def prefixRow (b : Bool) (w : Word) :=
  board p (u++b::w) u.length (Focus.duration p.prog u (w.length+1))

theorem prefixes (b : Bool) (w v : Word) (l : u.length=z.length) (d : w.length=v.length)
    (h : Focus.duration p.prog z (v.length+1)≤Focus.duration p.prog u (w.length+1)) :
    run (prefixRow p u b w)
      (period p*(Focus.duration p.prog u (w.length+1)-Focus.duration p.prog z (v.length+1)))=
        prefixRow p z b v := by
  obtain ⟨a,e,f⟩ := pass p u (b::w)
  obtain ⟨g,x,y⟩ := pass p z (b::v)
  rw [←l] at g x y
  rw [List.length_cons] at e x
  rw [prefixRow,prefixRow,←l]
  exact collapse (p:=p) a e g x (by simp [l,d]) (by rw [f,y];rfl) h

theorem ignored (b : Bool) (w v : Word) (h : w.length=v.length) :
    prefixRow p u b w=prefixRow p u b v := by
  have a := prefixes p u u b w v rfl h (by rw [h];exact Nat.le_refl _)
  rw [h,Nat.sub_self,Nat.mul_zero,run] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
