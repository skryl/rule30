import Rule30.ForwardLoomMedianQuiet

/-! The two raw fields are independent. After the clock and
the fixed E, repeat them in opposite order with complemented
roles to supply the right U arm. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits Token token lit stream mode group group_zero group_add group_size mode_size
  train train_size tail stream_add stream_cons)
open Sieve.Token

def width (d : Nat) := 3^d/2
def Fits (d : Nat) (u v : Bits) := u.length=width d ∧ v.length=width d
def steady (d : Nat) := List.replicate (3^d-width d) true
def loose (d : Nat) (u v : Bits) := u++v.map (!·)++steady d
def unit (b : Bool) := List.replicate 8 false++b::List.replicate 15 false
def strip (d : Nat) (u v : Bits) := (loose d u v).flatMap unit
def raw (d : Nat) (u v : Bits) :=
  strip d u v ++ (tail (2^d) ++ token E) ++ strip d v u
def size (d : Nat) := 24*(2*(3^d+width d)+2^d+1)
def amount (d : Nat) (u v : Bits) := (loose d u v).count true

def pair (q m k : Nat) (b : Bool) := train m k b ++ group U (q-m)
def tape (d m : Nat) (b : Bool) := pair (2*3^d) m (2^d) b
def stage (d m : Nat) (b : Bool) := atPhase 0 (tape d m b)
def radius (d m : Nat) := 3^d<2*m ∧ 2*m<3*3^d

theorem odd (d : Nat) : 3^d%2=1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.pow_succ];omega

theorem bounded (d : Nat) : width d+width d+1=3^d := by
  have := odd d
  unfold width
  omega

theorem absent (d m : Nat) : Safe (stage d m false) := by
  let xs := (List.replicate m U ++ (List.replicate (2^d) C ++ [G])) ++
    List.replicate (2*3^d-m) U
  have f : stream xs=tape d m false := by
    simp only [xs,stream_add,tape,pair,train,group,stream_cons,show stream []=[] from rfl,
      List.append_nil]
    rfl
  rw [stage,←f]
  apply perpetual _ (by decide)
  · simp [xs]
  simp [xs]

theorem write_units (xs : Bits) :
    ((xs.flatMap unit).length=24*xs.length) ∧
    Sweep 0 (xs.flatMap unit) 0 (group U (xs.count true)) := by
  induction xs with
  | nil => exact ⟨rfl,idle _⟩
  | cons b xs ih =>
    rw [List.flatMap_cons,List.length_append,ih.1,show (unit b).length=24 from rfl,
      List.length_cons,List.count_cons,Nat.add_comm (xs.count true),group_add]
    refine ⟨by omega,?_⟩
    have h : Sweep 0 (unit b) 0 (group U (if b==true then 1 else 0)) := by
      cases b <;> exact check 0 (unit _) (by decide +kernel)
    exact h.join ih.2

theorem write_clock (k : Nat) :
    (tail k).length=24*k ∧ Sweep 0 (tail k) 0 (group C k) := by
  induction k with
  | zero => exact ⟨rfl,idle _⟩
  | succ k ih =>
    rw [show tail (k+1)=lit 24 1++tail k from rfl,List.length_append,ih.1,
      show (lit 24 1).length=24 from rfl,Nat.add_comm k 1,group_add]
    exact ⟨by omega,(check 0 (lit 24 1) (by decide +kernel)).join ih.2⟩

variable {d : Nat} {u v : Bits}

theorem flip (h : Fits d u v) : Fits d v u := ⟨h.2,h.1⟩

theorem strip_length (h : Fits d u v) : (strip d u v).length=24*(3^d+width d) := by
  have := bounded d
  rw [strip,(write_units _).1,loose,List.length_append,List.length_append,h.1,
    List.length_map,h.2,steady,List.length_replicate]
  omega

theorem length (h : Fits d u v) : (raw d u v).length=size d := by
  rw [raw,List.length_append,List.length_append,List.length_append,strip_length h,
    strip_length (flip h),(write_clock _).1,show (token E).length=24 from rfl,size]
  omega

theorem charge (h : Fits d u v) :
    amount d u v+v.count true=3^d+u.count true := by
  have a : (v.map (!·)).count true+v.count true=v.length := by
    clear h
    induction v with
    | nil => rfl
    | cons b v ih => cases b <;> simp_all <;> omega
  have := bounded d
  have := h.2
  rw [amount,loose,List.count_append,List.count_append,steady,List.count_replicate_self]
  omega

theorem totals (h : Fits d u v) :
    radius d (amount d u v) ∧ amount d v u=2*3^d-amount d u v ∧
    (amount d u v=3^d ↔ u.count true=v.count true) := by
  have a := charge h
  have e := charge (flip h)
  have := bounded d
  have := List.count_le_length (l:=u) (a:=true)
  have := List.count_le_length (l:=v) (a:=true)
  unfold Fits at h
  unfold radius
  omega

def beginAt (d : Nat) (u v : Bits) := CTS.initial program (raw d u v)

theorem first (h : Fits d u v) :
    Walk (beginAt d u v) (size d) (stage d (amount d u v) true) := by
  have s : Sweep 0 (raw d u v) 0 (tape d (amount d u v) true) := by
    rw [raw,tape,pair,←(totals h).2.1]
    exact ((write_units (loose d u v)).2.join ((write_clock (2^d)).2.join
      (check 0 (token E) (by decide +kernel)))).join (write_units (loose d v u)).2
  rw [←length h]
  exact s.pass

end Rule30.ForwardLoom.Median
