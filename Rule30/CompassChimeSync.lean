import Rule30.CompassChimeTime

/-!
The old physical receivers can still be used. After a bounded
delay depending only on j, the prefix through both receivers is
exactly the corresponding prefix of the earlier device.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index)
open Turn (unit clock top)
open Ruler (frame)

def wait (j : Nat) := unit j*((4+81*2^j)%4)

theorem brief (j : Nat) : wait j≤6*2^j := by
  have a := Nat.mul_le_mul_left (unit j) (show (4+81*2^j)%4≤3 by omega)
  rw [wait]
  exact Nat.le_trans a (by rw [unit,Nat.pow_succ];omega)

theorem translate (x j d : Nat) : ∃ k, k%4=d%4 ∧
    clock (x+unit j*d)=clock x+unit j*k := by
  let z := 9*(x+1)+9*(2^j*d)
  have v : 2*(2*(9*(x+1))+9*(unit j*d))+1=4*z+1 := by
    unfold z unit
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  refine ⟨9*d*(4*z+1),?_,?_⟩
  · rw [Nat.mul_mod,show (4*z+1)%4=1 by omega,Nat.mul_one,Nat.mod_mod]
    omega
  rw [Turn.difference,v,←Nat.mul_assoc (unit j),Nat.mul_left_comm 9]

theorem reference (j : Nat) :
    clock (top j)=2^j+unit j*(4+81*2^j) := by
  rw [clock,Tally.rank,Turn.stretch_eq,top,Nat.sub_add_cancel (Nat.two_pow_pos j),
    Tally.stamp,unit,Nat.pow_succ']
  rw [Nat.mul_succ,Nat.mul_add (2*2^j),
    show 9*2^j*(2*(9*2^j))=2*2^j*(81*2^j) by
      rw [show 81=9*9 by decide];ac_rfl]
  rw [Nat.mul_comm _ 4]
  omega

theorem source {n j : Nat} (h : j=index n) :
    n=top j+unit j*(n/2^(j+1)) := by
  have a := Turn.starts h
  rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ] at a
  have u := Nat.two_pow_pos j
  rw [top,unit]
  change n+1=2^(j+1)*(n/2^(j+1))+2^j at a
  omega

theorem difference {n j : Nat} (h : j=index n) :
    ∃ m, clock n=n+1+wait j+2^(j+3)*m := by
  let d := n/2^(j+1)
  obtain ⟨k,e,f⟩ := translate (top j) j d
  rw [←source h,reference] at f
  have a : n+1=2^j+unit j*d := by
    have u := source h
    have v := Nat.two_pow_pos j
    unfold top at u
    unfold d
    omega
  let r := 4+81*2^j
  have v := Nat.mod_add_div k 4
  have u := Nat.mod_add_div r 4
  have p : d≤k := by
    have g := Turn.monotone (show top j≤n by have := source h;omega)
    rw [reference,f] at g
    have s : n-top j=unit j*d := by unfold d;have := source h;omega
    rw [s] at g
    exact Nat.le_of_mul_le_mul_left (by omega : unit j*d≤unit j*k) (Nat.two_pow_pos _)
  have g : r+k=d+(r%4+4*(r/4+(k/4-d/4))) := by omega
  refine ⟨r/4+(k/4-d/4),?_⟩
  rw [f,a,wait,show 2^(j+3)=unit j*4 from Nat.pow_add 2 (j+1) 2]
  change 2^j+unit j*r+unit j*k=_
  rw [Nat.add_assoc,←Nat.mul_add,g,Nat.mul_add,Nat.mul_add (unit j),←Nat.mul_assoc]
  unfold r
  omega

abbrev Panel := Turn.Panel

namespace Panel
variable (q : Panel)

def row (n : Nat) := q.stream (phase n)

theorem periodic (t j k : Nat) :
    ∀ i>q.tap j, q.stream (t+2^j*k) i=q.stream t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i p
    rw [Nat.mul_succ,←Nat.add_assoc,(q.cell _ j).2 i p,ih i p]

theorem sync {n j : Nat} (h : j=index n) :
    ∀ i>q.tag j, frame (q.row n) (q.P*wait j) i=q.entry n i := by
  have g := q.continuous (show phase n≤phase n+wait j by omega)
  rw [Nat.add_sub_cancel_left] at g
  obtain ⟨a,u⟩ := residue h
  obtain ⟨b,v⟩ := difference h
  rw [row,g,Turn.Panel.entry,v,u,show n+1+2^(j+4)*a+wait j=
    n+1+wait j+2^(j+3)*(2*a) by rw [Nat.pow_succ, Nat.mul_assoc];omega]
  exact fun i hi => (q.periodic _ (j+3) _ i hi).trans (q.periodic _ _ b i hi).symm

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
