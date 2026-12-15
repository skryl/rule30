import Rule30.CompassBellCrestExample

/-!
A shorter Bell clock. All marked and unmarked status values are
fixed modulo 13. Multiplication by 16 rotates a residue in a
three-cycle, and the two relevant rays already identify the head
and mark for every rotation. No lower carries are needed for this
observation at a genuine opening.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port.Signal (nextWord)

def color (a b : Bool) : Nat :=
  if b then if a then 13 else 10 else 9

def code (a b c : Bool) (h : Option Bool) :=
  match h with
  | none => 16-color a b
  | some e => (16*color c e-color a b-1)%13+1

def fee (p : Target) (j : Nat) (b : Bool) (u : Word) :=
  code (armed p j) b (armed p (j+1)) u.head?

def number (p : Target) : Nat → Word → Nat
  | _,[] => 1
  | j,b::u => 16*number p (j+1) u-fee p j b u

def age (p : Target) (j : Nat) (u : Word) := 2*(16^j*number p j u)+1

theorem rate (a b c : Bool) (h : Option Bool) :
    let v := match h with | none => 1 | some e => color c e
    1≤code a b c h ∧ code a b c h≤13 ∧
      (16*(v%13)+26-code a b c h)%13=color a b%13 := by
  cases h with
  | none => decide +revert +kernel
  | some e => decide +revert +kernel

variable (p : Target) (j : Nat) (b : Bool) (u : Word)

theorem positive : 0<number p j u := by
  induction u generalizing j with
  | nil => exact Nat.zero_lt_one
  | cons b u ih =>
    have g := (rate (armed p j) b (armed p (j+1)) u.head?).2.1
    have := ih (j+1)
    rw [number,fee];omega

theorem residue : number p j (b::u)%13=color (armed p j) b%13 := by
  induction u generalizing j b with
  | nil =>
    rw [number,number,fee,List.head?_nil]
    cases armed p j <;> cases b <;> rfl
  | cons c u ih =>
    have h := rate (armed p j) b (armed p (j+1)) (some c)
    dsimp only at h
    have e := ih (j+1) c
    have g := positive p (j+1) (c::u)
    rw [number,fee,List.head?_cons]
    omega

theorem pop :
    age p j (b::u)+2*16^j*fee p j b u=age p (j+1) u := by
  have h := (rate (armed p j) b (armed p (j+1)) u.head?).2.1
  have v := positive p (j+1) u
  rw [age,age,Nat.pow_succ,Nat.mul_assoc (16^j),Nat.add_right_comm,
    Nat.mul_assoc 2,←Nat.mul_add,←Nat.mul_add,number,fee,Nat.sub_add_cancel (by omega)]

theorem grow (v : Word) (ne : v≠[]) : age p j u<age p j (u++v) := by
  suffices ∀ i, number p i u<number p i (u++v) by
    unfold age
    have h := Nat.mul_lt_mul_of_pos_left (this j) (Nat.pow_pos (n:=j) (by decide : 0<16))
    omega
  induction u with
  | nil =>
    intro i
    cases v with
    | nil => contradiction
    | cons c w =>
      have h := positive p (i+1) w
      have a := (rate (armed p i) c (armed p (i+1)) w.head?).2.1
      rw [List.nil_append,number,number,fee]
      omega
  | cons a w ih =>
    intro i
    have l := ih (i+1)
    have q := (rate (armed p i) a (armed p (i+1)) (w++v).head?).2.1
    rw [List.cons_append,number,number.eq_2 p i a (w++v),fee,fee]
    omega

theorem progress : age p j u<age p (j+1) (nextWord p j u) := by
  cases u with
  | nil =>
    have h := Nat.pow_pos (a:=16) (n:=j) (by decide)
    rw [nextWord,age,age,number,number,Nat.pow_succ]; omega
  | cons b u =>
    have g : 0<fee p j b u := (rate ..).1
    have h := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) (Nat.pow_pos (n:=j) (by decide : 0<16))) g
    have a := pop p j b u
    rw [nextWord]
    by_cases v : emit p j b=[]
    · rw [v,List.append_nil];omega
    exact Nat.lt_trans (by omega) (grow p (j+1) u _ v)

theorem rotation (k : Nat) : 16^k%13=16^(k%3)%13 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k<3
    · rw [Nat.mod_eq_of_lt l]
    rw [show k=k-3+3 by omega,Nat.pow_add,Nat.mul_mod,ih _ (by omega),
       show (k-3+3)%3=(k-3)%3 by omega,show 16^3%13=1 by decide,Nat.mul_one,Nat.mod_mod]

private theorem table (k : Fin 3) (a b : Bool) :
    let t := (2*(16^k.val*color a b)+1)%26
    (Packet.evolve HeadPilot.word t).testBit 10=b ∧
    (Packet.evolve HeadPilot.word t).testBit 2=(a && b) := by
  decide +revert +kernel

theorem period :
    age p j (b::u)%26=(2*(16^(j%3)*color (armed p j) b)+1)%26 := by
  have g : 16^j*number p j (b::u)%13=16^(j%3)*color (armed p j) b%13 := by
    rw [Nat.mul_mod,rotation,residue,←Nat.mul_mod]
  unfold age;omega

theorem raw :
    frame HeadPilot.seed (age p j (b::u)) 10=b ∧
    frame HeadPilot.seed (age p j (b::u)) 2=(armed p j && b) := by
  rw [show (10:Int)=↑(10:Nat) by rfl,show (2:Int)=↑(2:Nat) by rfl,
    HeadPilot.upper _ _ (by decide),HeadPilot.upper _ _ (by decide),period]
  exact table ⟨j%3,by omega⟩ _ _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
