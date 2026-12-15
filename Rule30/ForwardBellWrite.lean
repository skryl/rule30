import Rule30.ForwardBellTrip

/-!
After a nonempty command the end slot is positive. The gain
exceeds the duration of the timing scan and probe even when
the physical pair arrives late. Each return begins the next
bit on the source pair. The empty production keeps the pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Pulse (Word)
open ForwardTandem (Film)
open Duet (slot Slot)
open Sync (age)

variable {L : Film} {O z j : Nat} {p : Target} {w : Word} {a : Position}

theorem write (f : Traces L O) (g : Ready O a) (e : O+a.t=age p z j w)
    (u : 0<j) (bit : Bool) :
    ∃ t, Write L z (slot p j) bit a (↑(rate z)*a.h) t ∧
      O+t=age p z j (w++[bit]) ∧ Ready O ⟨t,0⟩ := by
  let k := j+w.length
  let M := gain p z k w.isEmpty [bit]
  have hk : 0<k := Nat.add_pos_left u _
  obtain ⟨b,v,h,d⟩ := scan f g e
  obtain ⟨c,i,_,r,l⟩ := hop f h
  rw [d,twice] at r
  have t := early (O+b.t)
  rw [←l,d,twice] at t
  have high : now c<32*(a.t+M) := by
    have low : 3*(2*Heads.edge z (j+w.length))≤M := enough p z hk w.isEmpty bit
    unfold now
    omega
  have date : O+(a.t+M)=age p z j (w++[bit]) := by
    rw [←Nat.add_assoc,e]
    exact Sync.ageWrite ..
  have pos : 0<a.t+M := by omega
  refine ⟨_,⟨_,b,c,_,v,i,?_⟩,date,⟨Nat.add_pos_right _ pos,Nat.zero_le _⟩⟩
  rw [symbol f e,show w.head?.isNone=w.isEmpty by cases w <;> rfl]
  obtain ⟨a',b',_⟩ := moves i
  refine trip (rate_pos _) v.forward a' b' (Nat.le_of_lt high) ?_
  rw [r,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact payment p z hk w.isEmpty bit

structure Lane where
  pos : Position
  credit : Int

def source (t : Nat) : Lane := ⟨⟨t,0⟩,0⟩

def Live (O z : Nat) (x : Lane) :=
  Ready O x.pos ∧ x.credit=↑(rate z)*x.pos.h

inductive Emit (L : Film) (z : Nat) (i : Slot p) : Word → Lane → Lane → Prop
  | done {x} : Emit L z i [] x x
  | put {x y t b w} : Write L z i b x.pos x.credit t →
      Emit L z i w (source t) y → Emit L z i (b::w) x y

variable {i : Slot p} {x y l : Lane}

theorem Emit.unique (f : Emit L z i w x y) (g : Emit L z i w x l) : y=l := by
  induction f generalizing l with
  | done => cases g;rfl
  | put m _ ih =>
    cases g with
    | put h v => obtain rfl := m.unique h;exact ih v

theorem emit (f : Traces L O) (g : Live O z x) (e : O+x.pos.t=age p z j w)
    (u : 0<j) (a : Word) :
    ∃ y, Emit L z (slot p j) a x y ∧ Live O z y ∧ O+y.pos.t=age p z j (w++a) := by
  induction a generalizing w x with
  | nil => rw [List.append_nil];exact ⟨_,.done,g,e⟩
  | cons b a ih =>
    obtain ⟨t,h,m,k⟩ := write f g.1 e u b
    rw [←g.2] at h
    have l : Live O z (source t) := ⟨k,by simp [source]⟩
    obtain ⟨y,r,v,j'⟩ := ih l m
    rw [List.append_assoc] at j'
    exact ⟨_,.put h r,v,j'⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
