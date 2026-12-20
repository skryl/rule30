import Rule30.TrackSpoolBell
import Rule30.TrackSpoolFiveOrbit

/-!
A second connection. At one measured position the raw letter at
T−24 is odd parity, whereas the raw letter on exactly the same ray
nineteen ticks later tests for zero. The preceding sample on the
same absolute site is invariably low. This holds for any input
length and any number of cold letters.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open Five
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 4000

def Panel (x : Row) (s : Nat) (z : Int) (u : Count) :=
  Cross.border x s z 24=entry u ∧ Cross.view x (s+24) z 20=Second.stock

variable {x : Row} {s e n r : Nat} {z : Int} {bs : Word} {u : Count}

theorem finalPanel (h : Live x s z (Count.label n) r bs) (ne : bs≠[]) (a : 0<r) :
    Panel x s (edge z r bs.length) (Count.label (n+bs.count false)) := by
  induction bs generalizing z n with
  | nil => contradiction
  | cons b bs ih =>
    have p : n+(b::bs).count false=n+(if b then 0 else 1)+bs.count false := by
      cases b <;> simp <;> omega
    rw [p,List.length_cons,edge,Nat.mul_succ,Int.natCast_add,
      show z-(↑(Second.span r*bs.length:Nat)+↑(Second.span r:Nat))+20=
        edge (Second.lower z r) r bs.length by unfold Second.lower edge;omega]
    by_cases v : bs=[]
    · subst bs
      rw [List.count_nil,Nat.add_zero,←Count.step]
      have g := (Second.split _ h.2).1
      let k := Second.width r+100+Second.width (r-1)
      let head := Cross.fill Second.stock r ++ (Second.core b ++ Cross.fill Second.stock (r-1))
      have m : Second.lane r b=head++Second.stock := by
        have shift : Cross.fill Second.stock r=Cross.fill Second.stock (r-1)++Second.stock := by
          have c (j : Nat) : Cross.fill Second.stock (j+1)=Cross.fill Second.stock j++Second.stock := by
            induction j with
            | zero => rfl
            | succ j ih =>
              change Second.stock ++ Cross.fill Second.stock (j+1)=
                (Second.stock ++ Cross.fill Second.stock j) ++ Second.stock
              rw [ih,List.append_assoc]
          simpa [show r-1+1=r by omega] using c (r-1)
        rw [Second.lane,show head=Cross.fill Second.stock r ++
          (Second.core b ++ Cross.fill Second.stock (r-1)) from rfl,List.append_assoc,
          List.append_assoc,←shift]
      have f : head.length=k := by
        unfold head k
        rw [List.length_append,List.length_append,Second.size,Second.size,
          show (Second.core b).length=100 from rfl,Nat.add_assoc]
      have v : (Cross.cross (entry (Count.label n)) head).1=entry ((Count.label n).move b) := by
        unfold head
        rw [Cross.join,repeated];dsimp only
        rw [Cross.join,process,repeated]
      rw [m,show Second.span r=k+20 by unfold k Second.width Second.span;omega,Cross.collect] at g
      obtain ⟨p,q⟩ := List.append_inj g (by rw [Cross.length,f])
      have w := Cross.block x s z 24 k
      rw [h.1,p] at w
      rw [show edge (Second.lower z r) r [].length=z-↑k by
        simp only [edge,List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
        unfold k Second.lower Second.span Second.width;omega]
      exact ⟨(congrArg Prod.fst w).symm.trans v,q⟩
    have g := (Five.pass h).1
    rw [Count.step] at g
    exact ih g v

def takeBit (q : Cross.Column) (i : Nat) :=
  (q[i]?).map RingScan.Carry.bit

theorem bit (x : Row) (s : Nat) (z : Int) (k i : Nat) :
    takeBit (Cross.border x s z (k+1+i)) i=some (Cross.raw x (s+k) (z+1)) := by
  induction i with
  | zero =>
    simp only [Nat.add_zero,takeBit,Cross.border,List.getElem?_cons_zero,Option.map_some]
    exact congrArg some (Cross.localCell _ _ false).2
  | succ i ih =>
    rw [←Nat.add_assoc,Cross.border,takeBit,List.getElem?_cons_succ]
    exact ih

def exposed (u : Count) (m i : Nat) :=
  takeBit (Cross.cross (entry u) (Second.stock.take m)).1 i

theorem recovered (h : Panel x s z u) (k i m : Nat) (l : k+1+i=24) (a : m≤20) :
    exposed u m i=some (Cross.raw x (s+k) (z-↑m+1)) := by
  have w : Cross.view x (s+24) z m=Second.stock.take m := by
    have t := h.2
    rw [show 20=m+(20-m) by omega,Cross.collect] at t
    rw [←t,List.take_append_of_le_length (by rw [Cross.length];omega),
      List.take_of_length_le (by rw [Cross.length];omega)]
  have g := congrArg Prod.fst (Cross.block x s z 24 m)
  rw [h.1,w] at g
  unfold exposed
  rw [g]
  have f := bit x s (z-↑m) k i
  rw [l] at f
  exact f

theorem truth (u : Count) :
    exposed u 12 23=some u.odd ∧ exposed u 11 5=some false ∧ exposed u 12 4=some u.clear := by
  cases u <;> decide +kernel

theorem send (h : Panel x s z u) :
    Cross.raw x s (z-11)=u.odd ∧
    Cross.raw x (s+18) (z-10)=false ∧
    Cross.raw x (s+19) (z-11)=u.clear := by
  obtain ⟨p,t,c⟩ := truth u
  rw [recovered h 0 23 12 rfl (by decide),Nat.add_zero,show z-↑(12:Nat)+1=z-11 by omega] at p
  rw [recovered h 18 5 11 rfl (by decide),show z-↑(11:Nat)+1=z-10 by omega] at t
  rw [recovered h 19 4 12 rfl (by decide),show z-↑(12:Nat)+1=z-11 by omega] at c
  exact ⟨Option.some.inj p,Option.some.inj t,Option.some.inj c⟩

end Rule30.TrackSpool.Bell
