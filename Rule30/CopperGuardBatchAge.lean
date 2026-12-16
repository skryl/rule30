import Rule30.CopperGuardBatchLive

/-!
A quiet suffix adds one half period of the common raw tap.
The positive launch offsets have distinct 2-adic orders. These
facts depend on initial words only.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open Queue.Binary (bounds appended)

def origin (s n j : Nat) := age 0 (input s n j false)
def gap (s n j : Nat) := origin s n j-origin s n s
def order (j : Nat) := 12*j+5

theorem shiftBody (r : Nat) (w : Word) :
    body (Siren.encode (zeros r++w))+1=2^(4*r)*(body (Siren.encode w)+1) := by
  induction r with
  | zero => simp [zeros]
  | succ r ih =>
    rw [show zeros (r+1)=false::zeros r from List.replicate_succ,List.cons_append,
      Siren.first,body,body,body,body,Nat.mul_succ 4 r,Nat.pow_add,show 2^4=16 by decide,
      Nat.mul_right_comm,←ih]
    simp [Bool.toNat]
    omega

theorem tailBody (r : Nat) : body (Siren.encode (true::zeros r))=2^(4*(r+1)) := by
  have e := shiftBody r []
  rw [List.append_nil,show body (Siren.encode [])=0 from rfl,Nat.zero_add,Nat.mul_one] at e
  rw [Siren.first,body,body,body,body,Nat.mul_succ 4 r,Nat.pow_add,show 2^4=16 by decide]
  simp [Bool.toNat]
  omega

theorem gapPair (s n j : Nat) (h : j≤s) :
    age 0 (input s n j true)=origin s n j+2^(rank s n+1) := by
  have u := (timing s n j h).2.2.2.2
  have e : input s n j true = input s n j false++Siren.encode (tail s n j) := by
    simp [input,source,Siren.encode,plainJoin,Siren.join]
  rw [e,origin,age,age,appended,(lengths s n j h).1,tail,tailBody,←Nat.pow_add,
    show 4*span s j+4*(count s n-span s j-1+1)=rank s n by unfold rank;omega,
    Nat.pow_succ]
  simp only [Nat.pow_zero,Nat.one_mul]
  omega

theorem longer (u v : Word) (h : u.length<v.length) : body u<body v := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show u.length+1≤v.length from h)
  have := (bounds u).2
  have := (bounds v).1
  omega

theorem originLe (s n j : Nat) (h : j≤s) : origin s n s≤origin s n j := by
  rcases Nat.eq_or_lt_of_le h with rfl|e
  · exact Nat.le_refl _
  have a := separated s j s e (Nat.le_refl _)
  have u := (lengths s n j h).1
  have v := (lengths s n s (Nat.le_refl _)).1
  have := longer (input s n s false) (input s n j false) (by omega)
  simp only [origin,age,Nat.pow_zero,Nat.one_mul]
  omega

theorem originLt (s n j : Nat) (h : j≤s) : origin s n j<2^rank s n := by
  have a := (timing s n j h).2.2.2.2
  have g := (lengths s n j h).1
  have v := (bounds (input s n j false)).2
  have e := Nat.pow_le_pow_right (by decide : 0<2)
    (show (input s n j false).length+1+2≤rank s n by unfold rank;omega)
  rw [Nat.pow_add _ _ 2,show 2^2=4 by decide] at e
  simp only [origin,age,Nat.pow_zero,Nat.one_mul]
  omega

theorem prefixShape (s n j : Nat) :
    ∃ z, origin s n j=3+2^(order j)*(1+2*z) := by
  let w := false::(rep wordIn (3*j)++zeros (pad s j))
  let v := false::false::false::Siren.encode w
  have e : input s n j false=Siren.encode (zeros (3*j+1)++true::w) := by
    rw [input,source,if_neg (by decide),List.append_nil,stem,List.append_assoc,
      show zeros (3*j+1)=zeros (3*j)++[false] from List.replicate_succ',List.append_assoc]
    rfl
  refine ⟨1+body v,?_⟩
  have a := shiftBody (3*j+1) (true::w)
  rw [Siren.first true,body] at a
  change body (Siren.encode (zeros (3*j+1)++true::w))+1=
    2^(4*(3*j+1))*(1+1+2*body v+1) at a
  rw [origin,age,e,show order j=4*(3*j+1)+1 by unfold order;omega,Nat.pow_succ,
    Nat.mul_right_comm,show 1+2*(1+body v)=1+1+2*body v+1 by omega,←a]
  simp only [Nat.pow_zero,Nat.one_mul]
  omega

end Rule30.Copper.GuardBatch
