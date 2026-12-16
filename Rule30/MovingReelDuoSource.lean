import Rule30.MovingReelDuo

/-!
First decision and renewed work on the surviving input. Both
positions used below are actual source commands.
-/
namespace Rule30.MovingReel.Duo
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift digits decode stops)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (spin)

def strong (r : Digit) := [r,r,r,r]
def time (m j : Nat) (b : Bool) (n : Nat) := stamp (input m j b) (2+n)

theorem live {m j n : Nat} (l : n≤j) (b : Bool) :
    ∃z,Bead.At (input m j b) (time m j b n) (digit (spin b n))
      (if n=j then 1 else 0) z := by
  let i := m+2+(j-n)
  let k := j-n
  let x := digits (one i)++digits (one k)
  let w := strong (digit (spin b n))++digits (Depth.tree k)
  have e : queue m j b n=⟨0,x++digit (spin b n)::w⟩ := by
    rw [before m l,pair]
    unfold x
    rw [List.append_assoc];rfl
  have f := Bead.command (x:=x) (z:=w) (u:=input m j b) (t:=time m j b n) e
  have p : (send 0 x).write=(if n=j then 1 else 0) := by
    have h : 0<i := by unfold i;omega
    obtain ⟨d,a⟩ : ∃d,i=d+1 := ⟨i-1,by omega⟩
    unfold x
    rw [a,send.append,show one (d+1)=lift (one d) from rfl,(decode _).1]
    by_cases b : n=j
    · rw [if_pos b,show k=0 by unfold k;omega];rfl
    obtain ⟨u,q⟩ : ∃u,k=u+1 := ⟨k-1,by unfold k;omega⟩
    rw [if_neg b,q,show one (u+1)=lift (one u) from rfl,(decode _).1];rfl
  rw [p] at f
  exact ⟨_,f⟩

theorem resumed {j : Nat} {b : Bool} (v : spin b j=true) {m n : Nat} (l : n≤m) :
    ∃z,Bead.At (input m j b) (time m j b (j+2+n)) (digit (spin false n))
      (if n=m then 1 else 0) z := by
  let x := digits (one (m-n))
  let w := strong (digit (spin false n))
  have e : queue m j b (j+2+n)=⟨0,x++digit (spin false n)::w⟩ := later v l
  have f := Bead.command (x:=x) (z:=w) (u:=input m j b) (t:=time m j b (j+2+n)) e
  have p : (send 0 x).write=(if n=m then 1 else 0) := by
    unfold x
    by_cases h : n=m
    · rw [if_pos h,h,Nat.sub_self];rfl
    rw [if_neg h,show m-n=m-n-1+1 by omega,
      show one (m-n-1+1)=lift (one (m-n-1)) from rfl,(decode _).1]
  rw [p] at f
  exact ⟨_,f⟩

theorem clear (m : Nat) : turn (result m false)=spare m := by
  change send 0 (digits (lift (one m))++five 3)=_
  rw [send.append,(decode _).1,show send 0 (five 3)=⟨0,[]⟩ from rfl]
  simp [pre,spare]

theorem peels (m n : Nat) : turns (spare (m+n)) n=spare m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Nat.add_comm n 1,turns.add]
    change turns (turn (spare (m+n+1))) n=_
    rw [show turn (spare (m+n+1))=spare (m+n) from (decode _).1,ih]

theorem settled (m : Nat) : drains (result m false) := by
  rw [Depth.drop _ 1,show turns (result m false) 1=spare m from clear m]
  refine ⟨m+1,?_⟩
  rw [turns,show turns (spare m) m=spare 0 by simpa using peels 0 m]
  rfl

theorem loop (n : Nat) : turns ⟨1,five 2⟩ n=⟨1,five 2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turns,ih];rfl

theorem final (b : Bool) : drains (pending 0 b) ↔ b=false := by
  cases b with
  | false => exact iff_of_true ⟨2,rfl⟩ rfl
  | true =>
    rw [Depth.drop _ 1,show turns (pending 0 true) 1=⟨1,five 2⟩ from rfl]
    refine iff_of_false ?_ (by decide)
    rintro ⟨n,h⟩
    rw [loop] at h
    contradiction

theorem equivalent (m j : Nat) (b : Bool) (k : Nat) :
    stops (input m j b) ↔ drains (queue m j b k) := by
  rw [Depth.stops,halt,queue,ForwardLoom.Bobbin.Fifo.exact]
  exact Depth.drop _ _

theorem outcome (m j : Nat) (b : Bool) :
    stops (input m j b) ↔ spin b j=false ∨ spin false m=false := by
  cases h : spin b j with
  | false =>
    rw [equivalent _ _ _ (j+1),decision,h]
    exact iff_of_true (settled _) (.inl rfl)
  | true =>
    rw [equivalent _ _ _ (j+2+m),later h (Nat.le_refl m),Nat.sub_self,final]
    simp

end Rule30.MovingReel.Duo
