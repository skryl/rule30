import Rule30.TrackSingletonProbe

/-! The higher base-eight field cancels the unconsumed queue.
Only the two sensed bits, current length and the raw appendant
contribute to the external wait. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open TrackBeacon (Word tip queue put)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false

variable (q : Clock) (k : Nat)

def front (n : Nat) (d : Bool) (v : Word) := if n=1 then tip v else d

def fee (n : Nat) (b d : Bool) (v : Word) :=
  let m := n-1+v.length
  8*low q (k+1) m (front n d v) -
    (low q k n b+scale*(4+2*b.toNat))

def delay (n : Nat) (b d : Bool) (v : Word) :=
  2^(3*k)*(fee q k n b d v + scale*(2^(3*n)*Queue.body v))

theorem price (n : Nat) (b d : Bool) (v : Word) :
    0<fee q k n b d v ∧
    low q k n b+scale*(4+2*b.toNat)+fee q k n b d v=
      8*low q (k+1) (n-1+v.length) (front n d v) := by
  have a := limits q k n b
  have e := limits q (k+1) (n-1+v.length) (front n d v)
  have g : b.toNat≤1 := by cases b <;> decide
  simp only [fee,scale] at *
  omega

theorem positive (n : Nat) (b d : Bool) (v : Word) :
    0<delay q k n b d v :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.add_pos_left (price q k n b d v).1 _)

theorem travel (b : Bool) (u v : Word) :
    age q k (b::u)+delay q k (b::u).length b (tip u) v=age q (k+1) (u++v) := by
  have d : front (b::u).length (tip u) v=tip (u++v) := by
    cases u
    · rfl
    simp [front,tip]
  have p := (price q k (b::u).length b (tip u) v).2
  rw [d,List.length_cons,Nat.add_sub_cancel] at p
  rw [age,age,delay,show tip (b::u)=b by rfl,Queue.body,Queue.append,List.length_cons,
    List.length_append,Nat.mul_succ 3 k,Nat.pow_add 2 (3*k) 3,
    show 2^3=8 by decide,Nat.mul_assoc (2^(3*k)) 8,←Nat.mul_add]
  apply congrArg (2^(3*k)*·)
  rw [Nat.mul_succ,Nat.pow_add,show 2^3=8 by decide,
    Nat.mul_comm (2^(3*u.length)) 8,Nat.mul_assoc 8]
  unfold scale at *
  omega

def produced (shape : List Nat) (x : Row) (b : Bool) : Word :=
  if b then Queue.Fast.fetchRaw shape (q.table shape.sum x) (3*k) else []

def wait (c : Clock) (shape : List Nat) (n : Nat) (x : Row) :=
  let b := data q c k n x
  delay q k n b (look q c k n b x) (produced c k shape x b)

theorem fetch {P : Word} (h : q.Loaded (table P)) (b : Bool) (t : Nat) :
    produced q k (Queue.Fast.shape (table P)) (q.row t) b=put P k b := by
  have e : Queue.phase (table P) (3*k)=HiddenTile.Ivy.Fifo.cursor (table P) k := by
    apply Fin.ext
    change (3*k/3)%8=k%8
    rw [show 3*k/3=k by omega]
  rw [produced,q.rawRead h,Queue.Fast.fetched,e]
  rfl

theorem transition (c : Clock) {P w : Word} (h : c.Loaded (table P)) (e : queue P w k≠[])
    (r : Nat) (t : c.E+r=age q k (queue P w k)) :
    let u := queue P w k
    let s := wait q k c (Queue.Fast.shape (table P)) u.length (c.row r)
    0<s ∧ age q k u+s=age q (k+1) (queue P w (k+1)) := by
  dsimp only
  obtain ⟨b,u,f⟩ := List.exists_cons_of_ne_nil e
  rw [TrackBeacon.step f,f]
  rw [f] at t
  simp only [wait,dataAge q c k r _ t,show tip (b::u)=b by rfl,lookAge q c k r b u t,fetch c k h]
  exact ⟨positive ..,travel ..⟩

end Rule30.TrackSingleton
