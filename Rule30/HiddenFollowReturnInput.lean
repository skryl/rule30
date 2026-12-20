import Rule30.HiddenFollowReturnBranch

/-!
An ordinary two-input installation. One cell at 13 supplies A, the
leading 78-cell block supplies C, then the remaining blocks carry
arbitrary data. The right tail is zero. A finite data word has a
fixed period-26 left tail.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def push (c : Bool) (w : Data) : Data
  | 0 => c
  | i+1 => w i

def header : Nat := 0x5b5675ac9b

def foundation (w : Data) : Row :=
  fun i => if i<0 then braid (Relay.tags w) 50 i else header.testBit i.toNat

def install (a c : Bool) (w : Data) := put (foundation (push c w)) 13 a

theorem present (w : Data) : Before (foundation w) 0 w false := by
  constructor
  · intro i l
    rw [foundation,if_pos l,Int.sub_zero]
  have z : 0<(Relay.table false 50).count ∧ (Relay.table false 50).value 0=header := by
    decide +kernel
  refine ⟨0,z.1,fun i _ => ?_⟩
  rw [foundation,if_neg (by omega),z.2,Int.zero_add,show (↑i:Int).toNat=i by omega]

theorem pin (c : Bool) (w : Data) (i : Int) :
    install false c w i≠install true c w i ↔ i=13 := by
  by_cases e : i=13 <;> simp [install,put,e]

theorem east (a c : Bool) (w : Data) (i : Int) (l : 44≤i) : install a c w i=false := by
  rw [install,put,if_neg (by omega),foundation,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : header<2^44)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem west (a c : Bool) (w : List Bool) (i : Int) (l : i< -78*(↑w.length+1)) :
    install a c (stream w) i=lane false 50 i := by
  rw [install,put,if_neg (by omega),foundation,if_pos (by omega),braid,Relay.tags]
  have z := (show ∀ k : Nat, w.length≤k → stream w k=false from by
    intro k m
    rw [stream,List.getElem?_eq_none m];rfl)
  have e : push c (stream w) ((-1-i/26).toNat/3)=false := by
    rw [show (-1-i/26).toNat/3=((-1-i/26).toNat/3-1)+1 by omega,push]
    exact z _ (by omega)
  rw [e]
  simp

theorem starts (a c : Bool) (w : Data) : Ready (install a c w) 13 a c :=
  (present (push c w)).ready.set a

theorem returns (a c : Bool) (w : Data) :
    install a c w 13=a ∧ Returns (install a c w) 13 (update a c) :=
  ⟨(starts a c w).input,(starts a c w).returns⟩

theorem wave (a : Bool) (w : Data) (n : Nat) :
    Warm (frame (install a false w) (arrival a+68*n)) (-78-78*↑n) (fun i => w (i+n)) := by
  have h := (present (push false w)).forever rfl a n
  exact h

theorem later (w : Data) (n : Nat) :
    Warm (frame (install true false w) (18+68*n)) (anchor n)
      (fun i => push false w (i+n)) := by
  have h := present (push false w)
  have u := h.high
  rw [Int.zero_add] at u
  rw [install,u]
  have q := (complete h.cold h.hot (by decide)).travel n
  rw [←Ruler.add,show (0:Int)-78*↑n=anchor n by unfold anchor;omega] at q
  exact q

end Rule30.HiddenFollow.Loop
