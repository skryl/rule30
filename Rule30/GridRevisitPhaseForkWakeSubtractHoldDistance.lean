import Rule30.GridRevisitPhaseForkWakeSubtractHoldDenseRead

/-!
A balanced 11-instruction block reads A and B from separate XOR
instructions. The next seven operands are zero. Reading !B and !A
restores the Boolean state. The elapsed charge is 1+8*(A XOR B).
Thus every mismatch adds precisely one short wait to the marker.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance
open HiddenFollow.Pair (Bits)
set_option maxHeartbeats 4000000

def block (a b : Bool) : Bits
  | 0 => a
  | 1 => b
  | 9 => !b
  | 10 => !a
  | _ => false

def jobs (n : Nat) := 11*n+1
def code (a b : Bits) (c : Bool) (n : Nat) : Bits := fun i =>
  if i=11*n then !c else block (a (i/11)) (b (i/11)) (i%11)
def distance (a b : Bits) : Nat → Nat
  | 0 => 0
  | i+1 => distance a b i+(a i ^^ b i).toNat
def count (a b : Bits) (n r : Nat) := 135*r+distance a b n
def nominal (n : Nat) := Half.base (jobs n)+34*n
def point (n : Nat) := Half.source (jobs n)
def phase (n : Nat) := 24+85*jobs n
def core (a b : Bits) (c : Bool) (n r : Nat) :=
  Xor.machine (Table.Logic.ask r) (Table.Logic.ask r) (code a b c n)
def load (a b : Bits) (c : Bool) (n r : Nat) :=
  Dense.mount (core a b c n r) (point n) (phase n) (nominal n)

theorem word (x y : Bool) :
    Xor.value true (block x y) 2=(!(x ^^ y)) ∧
    Xor.value true (block x y) 11=true ∧
    Xor.charge true (block x y) 11=1+8*(x ^^ y).toNat := by
  cases x <;> cases y <;> decide

theorem extension {f g : Bits} {m u : Nat} (e : ∀i,i<u → f (m+i)=g i) :
    Xor.value true f (m+u)=Xor.value (Xor.value true f m) g u ∧
    Xor.charge true f (m+u)=Xor.charge true f m+Xor.charge (Xor.value true f m) g u := by
  induction u with
  | zero => exact ⟨rfl,rfl⟩
  | succ u ih =>
    obtain ⟨s,r⟩ := ih (fun i l=>e i (by omega))
    rw [←Nat.add_assoc]
    simp only [Xor.value,Xor.charge,s,r,e _ (Nat.lt_succ_self _),Nat.add_assoc,and_self]

variable (a b : Bits) (c : Bool) (n r : Nat)

theorem lane (j : Nat) (l : j<n) (u : Nat) (h : u≤11) :
    Xor.value true (code a b c n) (11*j+u)=
      Xor.value (Xor.value true (code a b c n) (11*j)) (block (a j) (b j)) u ∧
    Xor.charge true (code a b c n) (11*j+u)=Xor.charge true (code a b c n) (11*j)+
      Xor.charge (Xor.value true (code a b c n) (11*j)) (block (a j) (b j)) u := by
  apply extension
  intro i p
  rw [code,if_neg (by omega),show (11*j+i)/11=j by omega,show (11*j+i)%11=i by omega]

theorem bank (j : Nat) (h : j≤n) :
    Xor.value true (code a b c n) (11*j)=true ∧
    Xor.charge true (code a b c n) (11*j)=j+8*distance a b j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨v,w⟩ := ih (by omega)
    obtain ⟨f,g⟩ := lane a b c n j h 11 (by decide)
    obtain ⟨_,l,z⟩ := word (a j) (b j)
    rw [Nat.mul_succ 11 j,f,g,v,w,l,z,distance]
    exact ⟨rfl,by omega⟩

theorem comparison (j : Nat) (l : j<n) :
    Xor.value true (code a b c n) (11*j+2)=(!(a j ^^ b j)) := by
  rw [(lane a b c n j l 2 (by decide)).1,(bank a b c n j (by omega)).1,(word _ _).1]

theorem computed :
    Xor.value true (code a b c n) (jobs n)=c ∧
    Xor.charge true (code a b c n) (jobs n)=n+8*distance a b n := by
  obtain ⟨s,u⟩ := bank a b c n n (Nat.le_refl _)
  rw [jobs,Xor.value,Xor.charge,s,u,show code a b c n (11*n)=(!c) by simp [code]]
  cases c <;> exact ⟨rfl,rfl⟩

theorem generated : Fetch.Signal (core a b c n r) (point n) (phase n)
    (nominal n+34*(8*count a b n r)) c := by
  have z := Half.computed (Table.Logic.ask r) (code a b c n) (Table.Logic.first r) (jobs n)
  have h : Table.Logic.ask r (4*r)=true := decide_eq_true rfl
  rw [Half.count,Half.data,h,(computed a b c n).1,(computed a b c n).2,
    show Half.base (jobs n)+34*(270*(4*r)+(n+8*distance a b n))=
      nominal n+34*(8*count a b n r) by unfold nominal count;omega] at z
  exact z

theorem ready : Dense.Ready (load a b c n r) (point n) (nominal n) (count a b n r) c :=
  Dense.mounted (generated a b c n r)

theorem equal : distance a b n=0 ↔ ∀i,i<n → a i=b i := by
  induction n with
  | zero => simp [distance]
  | succ n ih =>
    rw [distance,show distance a b n+(a n ^^ b n).toNat=0 ↔ distance a b n=0 ∧ (a n ^^ b n).toNat=0 by omega,ih,show (a n ^^ b n).toNat=0 ↔ a n=b n by
      cases a n <;> cases b n <;> decide]
    constructor
    · rintro ⟨l,f⟩ i h
      by_cases e : i=n
      · rwa [e]
      exact l i (by omega)
    intro h
    exact ⟨fun i l=>h i (by omega),h _ (by omega)⟩

theorem detect :
    (∃u,Dense.Break (load a b c n r) (point n) (nominal n) (count a b n r) u) ↔
      0<r ∨ ∃i,i<n ∧ a i≠b i := by
  rw [(ready a b c n r).detect]
  have f := equal a b n
  unfold count
  constructor
  · intro h
    by_cases s : 0<r
    · exact Or.inl s
    right
    have e : ¬distance a b n=0 := by omega
    rw [f] at e
    simpa using e
  rintro (h|⟨i,l,e⟩)
  · omega
  have z : distance a b n≠0 := fun q=>e (f.mp q i l)
  omega

theorem read (m : Nat) :
    Dense.value (load a b c n r) (point n) (nominal n) (count a b n r) c m=
      (135*r+distance a b n)%2^m := (ready a b c n r).read m

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance
