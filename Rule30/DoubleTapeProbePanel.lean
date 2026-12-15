import Rule30.DoubleTapeProbeColumns

/-! A phase at which three physical tap bits are independent.
All other cells between rays −17 and 10 are fixed. Every one of
the eight settings is an exact phase of the unbounded clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

private theorem empty : Fits zero (-17) 15 30720 := by
  intro j hj
  exact (show ∀ i : Fin 15, zero (-17+↑i.val)=(30720:Nat).testBit i.val
    by decide +kernel) ⟨j,hj⟩

private theorem locate (k : Nat) (i : Fin 7) (q : Fin 15)
    (h : Columns.opening i=radix k)
    (b : (Columns.word i).testBit q.val≠(30720:Nat).testBit q.val)
    (e : ∀ j : Fin 15, q.val<j.val →
      (Columns.word i).testBit j.val=(30720:Nat).testBit j.val) :
    tap k= -17+↑q.val := by
  have v := Columns.snapshot i
  rw [h] at v
  apply (tap.first k).unique
  constructor
  · rw [v _ q.isLt,empty _ q.isLt]
    exact b
  intro j hi
  by_cases l : -2≤j
  · rw [age.east _ _ l,zero.east _ l]
  have t := e ⟨(j+17).toNat,by omega⟩ (by dsimp;omega)
  have w := (v (j+17).toNat (by omega)).trans (t.trans (empty _ (by dsimp;omega)).symm)
  rwa [show (-17:Int)+↑(j+17).toNat=j by omega] at w

theorem tap.concrete : tap 0= -12 ∧ tap 1= -16 ∧ tap 2= -17 := by
  refine ⟨locate 0 1 5 ?_ ?_ ?_,locate 1 3 1 ?_ ?_ ?_,locate 2 6 0 ?_ ?_ ?_⟩ <;>
    decide +kernel

namespace Panel

def bits (u v w : Bool) := 31320+32*u.toNat+2*v.toNat+w.toNat
def slot (u v : Bool) : Fin 4 := if u then (if v then 1 else 3) else (if v then 2 else 0)
def start (u v : Bool) := 6+8*(slot u v).val
def index (u v w : Bool) := start u v+32*(u ^^ w).toNat
def Ready (x : Row) (u v w : Bool) (n : Nat) :=
  Stored x false n ∧ Fits x (-17) 15 (bits u v w)
def make (u v w : Bool) (n : Nat) (y : Row) :=
  install (index u v w) n 2 y

variable {x : Row} {u v w : Bool} {n : Nat}

private theorem base (u v : Bool) : Fits (age (start u v)) (-17) 15 (bits u v u) := by
  let i : Fin 7 := [0,2,4,5][(slot u v).val]!
  have eq : Columns.opening i=start u v ∧ Columns.word i=bits u v u := by
    unfold i
    decide +revert +kernel
  rw [←eq.1,←eq.2]
  exact Columns.snapshot _

private theorem complement (a d : Nat) (h : Fits (age a) (-17) 15 d) :
    Fits (age (a+32)) (-17) 15 (d ^^^ 1) := by
  have t := toggle a 2
  rw [tap.concrete.2.2,show radix 2=32 by rfl] at t
  intro i hi
  rw [Nat.testBit_xor]
  by_cases z : i=0
  · subst i
    rw [Int.natCast_zero,Int.add_zero,←h 0 (by decide),Int.natCast_zero,Int.add_zero]
    exact (show ∀ b c : Bool, b≠c → b=(c ^^ (1:Nat).testBit 0) by decide) _ _ t.1
  rw [t.2 _ (by omega),h _ hi,(show ∀ j : Fin 15, j.val≠0 →
    (1:Nat).testBit j.val=false by decide) ⟨i,hi⟩ z,Bool.xor_false]

theorem pattern (u v w : Bool) : Fits (age (index u v w)) (-17) 15 (bits u v w) := by
  rw [index]
  by_cases q : w=u
  · subst w
    rw [Bool.xor_self,show 32*false.toNat=0 by rfl,Nat.add_zero]
    exact base _ _
  rw [(show ∀ b c : Bool, c≠b → 32*(b ^^ c).toNat=32 by decide) _ _ q,
    (show ∀ b c d : Bool, d≠b → bits b c d=bits b c b ^^^ 1 by decide) _ _ _ q]
  exact complement _ _ (base u v)

theorem make.ready (u v w : Bool) (n : Nat) (y : Row) :
    Ready (make u v w n y) u v w n := by
  refine ⟨(install.band _ _ _ _).stored,?_⟩
  intro i hi
  rw [make,install,if_pos (by rw [tap.concrete.2.2];omega),load,if_pos (by omega)]
  exact pattern _ _ _ _ hi

theorem Ready.now (h : Ready x u v w n) (j : Int) (lo : -17≤j) :
    clearEast x j=age (index u v w) j := by
  rw [clearEast]
  by_cases z : -2≤j
  · rw [age.east _ _ z,seed]
    split
    · have c := h.1.1 (j+2).toNat (by omega)
      rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at c
    rfl
  rw [if_pos (by omega)]
  have r := (h.2 (j+17).toNat (by omega)).trans
    (pattern _ _ _ _ (by omega)).symm
  rwa [show (-17:Int)+↑(j+17).toNat=j by omega] at r

theorem Ready.band (h : Ready x u v w n) : Band x 2 (index u v w) n := by
  let y : Row := fun j => if j< -17 then age (index u v w) j else x j
  have v : Live y (index u v w) n := by
    refine ⟨h.1.same (fun _ _ => if_neg (by omega)),?_⟩
    funext j
    by_cases lo : j< -17
    · rw [clearEast,if_pos (by omega)]
      exact if_pos lo
    rw [←h.now j (by omega),clearEast,clearEast]
    split
    · exact if_neg lo
    rfl
  exact ⟨y,v,fun j lo => (show y j=x j from if_neg
    (by rw [tap.concrete.2.2] at lo;omega)).symm⟩

theorem Ready.read (h : Ready x u v w n) :
    x (-12)=u ∧ x (-16)=v ∧ x (-17)=w := by
  have g : ∀ a b c : Bool, (bits a b c).testBit 5=a ∧
      (bits a b c).testBit 1=b ∧ (bits a b c).testBit 0=c := by decide
  exact ⟨(h.2 5 (by decide)).trans (g _ _ _).1,(h.2 1 (by decide)).trans (g _ _ _).2.1,
    (h.2 0 (by decide)).trans (g _ _ _).2.2⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
