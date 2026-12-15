import Rule30.CompassBellCrestSplitCompare

/-!
The clock contracts by a factor of three. A separate two-symbol
tail doubles every pass under the Thue–Morse substitution.
The counter comparison therefore occurs on a growing computation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)

def value (b : Bool) := if b then P else Q
def body (u : Word) := u.flatMap value
def grow (u : Word) := u.flatMap (fun b => [b,!b])

theorem bodySize (u : Word) : (body u).length=36*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have e : (value b).length=36 := by cases b <;> decide
    rw [show body (b::u)=value b++body u from rfl,List.length_append,e,ih,List.length_cons]
    omega

theorem growth (u : Word) : (grow u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [show grow (b::u)=b::(!b)::grow u from rfl,List.length_cons,List.length_cons,ih,
      List.length_cons]
    omega

theorem growing (u : Word) : Block start start (body u) (body (grow u)) := by
  induction u with
  | nil => exact stay _
  | cons b u ih =>
    have e : Block start start (value b) (value b++value (!b)) := by
      cases b <;> unfold Block <;> decide +kernel
    rw [show grow (b::u)=b::(!b)::grow u from rfl]
    change Block _ _ _ (value b++(value (!b)++body (grow u)))
    rw [←List.append_assoc]
    exact e.append ih

def tape (h : Nat) (u v : Word) :=
  copies C (3^h)++pair u++copies G (3^h)++body v

theorem moves (h : Nat) (u v : Word) :
    Block start start (tape (h+1) u v) (tape h (half false u) (grow v)) := by
  rw [tape,tape,Nat.pow_succ']
  exact (((leading _).append (mirrored false _)).append (trailing _)).append (growing _)

theorem finalStep (v : Word) :
    Block start start (tape 0 [] v) (body (grow v)) := by
  have e := (endClock.1.append endClock.2).append (growing v)
  simpa only [tape,Nat.pow_zero,copies,pair,List.append_nil,List.nil_append] using e

theorem tapeLength (h : Nat) (u v : Word) :
    (tape h u v).length=36*(3^h+u.length+v.length) := by
  rw [tape,List.length_append,List.length_append,List.length_append,size,size,
    show C.length=12 from rfl,show G.length=24 from rfl,pairSize,bodySize]
  omega

def date : Nat → Word → Word → Nat
  | 0,_,_ => 15
  | h+1,u,v => (tape (h+1) u v).length+date h (half false u) (grow v)

def cap : Nat → Nat → Nat → Nat
  | 0,_,_ => 15
  | h+1,m,n => 36*(3^(h+1)+m+n)+cap h m (2*n)

theorem budget (h : Nat) {m : Nat} (u v : Word) (l : u.length≤m) :
    15≤date h u v ∧ date h u v≤cap h m v.length := by
  induction h generalizing u v with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ h ih =>
    specialize ih (half false u) (grow v) (Nat.le_trans (shorter _ _) l)
    rw [growth] at ih
    rw [date,cap,tapeLength]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
