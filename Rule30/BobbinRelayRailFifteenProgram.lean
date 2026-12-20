import Rule30.BobbinRelayRailFifteenCount

/-!
Pair two equal-width records and consume three pulses. The two bits
00, 01 or 10, 11 command DEC, HOLD, INC respectively. Future records
come back exactly, including their guard cells, after each order.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Script := Nat → Bool

def supply (x : Tape) (n : Nat) (f : Script) (j : Nat) :=
  ∀ r, Window x (n+237*r) 237 (record (f (j+r)))

def stock (f : Script) : Tape := fun u => record (f (u/237)) (u%237)
def initial (f : Script) := Rec.concat (7 : Nat).testBit 5 (stock f)

def allowance (f : Script) (j i : Nat) :=
  i+(f (2*j)).toNat+(f (2*j+1)).toNat

def count (f : Script) : Nat → Nat
  | 0 => 0
  | j+1 => allowance f j (count f j)-1

def Safe (f : Script) (m : Nat) := ∀ j<m,0<allowance f j (count f j)

def cut (j : Nat) := 5+474*j

structure ReadyAt (x : Tape) (f : Script) (j : Nat) : Prop where
  value : Has x (cut j) (count f j)
  future : supply x (cut j) f (2*j)

variable {x : Tape} {n i j : Nat} {f : Script}

theorem stocked (f : Script) : ReadyAt (initial f) f 0 := by
  refine ⟨boot _,?_⟩
  intro r t ht
  simp only [initial,cut,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Rec.concat,
    if_neg (show ¬5+237*r+t<5 by omega),stock]
  rw [show (5+237*r+t-5)/237=r by omega,show (5+237*r+t-5)%237=t by omega]

theorem supply.next (s : supply x n f j) :
    Window x n 237 (record (f j)) ∧ supply x (n+237) f (j+1) := by
  refine ⟨s 0,fun r => ?_⟩
  rw [show n+237+237*r=n+237*(1+r) by omega,Nat.add_assoc]
  exact s (1+r)

theorem supply.keep (s : supply x n f j) (h : Has x n i) (l : 3≤i) :
    supply (passes x 45) n f j := by
  have a (r : Nat) : ∃ k,3≤k ∧ Has x (n+237*r) k := by
    induction r with
    | zero => exact ⟨i,l,h⟩
    | succ r ih =>
      obtain ⟨k,hk,v⟩ := ih
      rw [show n+237*(r+1)=n+237*r+237 by omega]
      exact ⟨_,Nat.le_trans hk (Nat.le_add_right _ _),add v (s r)⟩
  intro r
  obtain ⟨k,hk,v⟩ := a r
  exact again (j:=3) (s r) v hk

theorem weight_eq (b : Bool) : weight b=1+b.toNat := by cases b <;> decide

theorem pair (h : Has x n i) (s : supply x n f (2*j))
    (ok : 0<allowance f j i) :
    Has (passes x 45) (n+474) (allowance f j i-1) ∧
    supply (passes x 45) (n+474) f (2*(j+1)) := by
  obtain ⟨a,u⟩ := s.next
  obtain ⟨b,v⟩ := u.next
  have e := add (add h a) b
  rw [weight_eq,weight_eq,show i+(1+(f (2*j)).toNat)+(1+(f (2*j+1)).toNat)=
    allowance f j i+2 by unfold allowance;omega, Nat.add_assoc] at e
  rw [Nat.add_assoc,show 2*j+1+1=2*(j+1) by omega] at v
  have r := e.drop (j:=3) (by omega)
  rw [show allowance f j i+2-3=allowance f j i-1 by omega] at r
  exact ⟨r,v.keep e (by omega)⟩

theorem ReadyAt.run (s : ReadyAt x f j) (ok : 0<allowance f j (count f j)) :
    ReadyAt (passes x 45) f (j+1) := by
  have h := pair s.value s.future ok
  rw [show cut j+474=cut (j+1) by unfold cut; omega] at h
  exact ⟨h.1,h.2⟩

theorem execute (ok : Safe f j) : ReadyAt (passes (initial f) (45*j)) f j := by
  induction j with
  | zero => exact stocked f
  | succ j ih =>
    rw [show 45*(j+1)=45*j+45 by omega,passes_add]
    exact (ih (fun k l => ok k (by omega))).run (ok j (by omega))

theorem exterior {k : Nat} {b : Bool} (q : ∀ t≥k,f t=b) (r : Nat)
    (l : 5+237*k≤r) : initial f r=record b ((r-5)%237) := by
  rw [initial,Rec.concat,if_neg (by omega),stock,q _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
