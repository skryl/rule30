import Rule30.BobbinGuardSpan

/-! A complete spurious run fitting inside one Y wait can make
at most three writes, all of the single-symbol form. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (age body elapsed)
open Fifo.BoardTail (onlyThree)
open Fifo.Lace (Pairs)
open Fifo.Lace.Return (input)
set_option Elab.async false
set_option maxRecDepth 12000

variable {j k R t n m : Nat} {v : Word} {u : Pairs}

theorem afterY (h : Window u j) :
    age (j+1) (line source (input u) (j+1))<5*2^(j+Width u j+4) := by
  obtain ⟨x,z,y⟩ := h.2.2.1
  have g := (Queue.Binary.bounds x).2
  have := Nat.two_pow_pos x.length
  rw [Nat.pow_succ] at g
  rw [Width,z,List.length_cons,y,age,Queue.Binary.appended,show body Y=35 from rfl,
    Nat.pow_succ,Nat.mul_assoc,show j+(x.length+1)+4=j+(x.length+5) by omega,
    Nat.pow_add,Nat.pow_add 2 x.length,show (2^5:Nat)=32 from rfl,Nat.mul_left_comm 5]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem fit (h : 2^(R+1)<age k v) (z : age (k+t) []<5*2^(R+4)) :
    k+t≤R+3 ∧ R≤k+v.length+1 := by
  have a : 2^(k+t)<2^(R+4) := by
    rw [age,body] at z
    omega
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  refine ⟨by omega,?_⟩
  by_cases u : k+v.length+2≤R
  · have f := Nat.pow_le_pow_right (by decide : 0<2)
      (show k+v.length+3≤R+1 by omega)
    rw [Nat.pow_add 2 (k+v.length),show (2^3:Nat)=8 from rfl] at f
    have := (bracket k v).2
    omega
  omega

theorem small (h : 2^(R+1)<age k v) (z : age (k+t) []<5*2^(R+4))
    (e : line source v t=[]) :
    onlyThree (Fifo.read v 0).ones ∧ (Fifo.read v 0).ones.length≤3 := by
  obtain ⟨a,b⟩ := fit h z
  have f := Fifo.BoardTail.twoWaves (Nat.zero_le t) e
  change 0+v.length+_≤t at f
  have r := Fifo.BoardTail.enough (Fifo.read v 0).write (Fifo.read v 0).ones
  have m : (Fifo.read v 0).ones.length≤v.length := Fifo.BoardTail.noMore ..
  have o : onlyThree (Fifo.read v 0).ones := by
    rcases Fifo.BoardTail.cheap
      (q:=(Fifo.read v 0).write) (xs:=(Fifo.read v 0).ones) (by omega) with g|⟨_,_,_,g⟩
    · exact g
    omega
  refine ⟨o,?_⟩
  by_cases d : 4≤(Fifo.read v 0).ones.length
  · have y := (Fifo.BoardTail.spaced (q:=Fifo.phase 0) (v:=v) o).1
    have l : 16≤2^v.length := Nat.pow_le_pow_right (by decide : 0<2)
      (show 4≤v.length by omega)
    have p : age k v≤2^(k+v.length+2) := by
      rw [age,Nat.add_assoc,Nat.pow_add,Nat.pow_add 2 v.length,show (2^2:Nat)=4 from rfl]
      exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k+v.length+2≤R+1 by omega)
    omega
  omega

def Complete (u : Pairs) (j k n : Nat) (v : Word) (t m : Nat) :=
  Insert (clock u) source (input u) j k n v ∧ k%5=0 ∧
    Walk (clock u) source n t m ∧ line source v t=[] ∧ m<elapsed source (input u) (j+1)

theorem limit (h : Window u j) (a : Complete u j k n v t m) :
    onlyThree (Fifo.read v 0).ones ∧ (Fifo.read v 0).ones.length≤3 ∧
      t=v.length+(Fifo.read v 0).ones.length := by
  obtain ⟨i,p,w,e,d⟩ := a
  have r := (scaled (table u) (origin i p)).mp w
  have f : (clock u).E+m=2^k*age t (line source v t) := r.2
  rw [e,age,←Nat.mul_assoc,←Nat.pow_add,←age] at f
  have l := i.1
  have z := i.2.2.1
  have y := (bracket j (line source (input u) j)).1
  have q := afterY h
  have c : (clock u).E=age 0 (input u) := rfl
  unfold elapsed at l d
  change age j (line source (input u) j)-age 0 (input u)<n at l
  change m<age (j+1) (line source (input u) (j+1))-age 0 (input u) at d
  change 2^(j+Width u j+1)<_ at y
  obtain ⟨o,b⟩ := small (k:=k) (R:=j+Width u j) (by omega) (by omega) e
  have date := Fifo.BoardTail.endDate (Nat.zero_le _) r.1 e o
  rw [Nat.zero_add] at date
  exact ⟨o,b,date⟩

end Rule30.ForwardLoom.Bobbin.Guard
