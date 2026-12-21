import Rule30.GridRevisitMajorityHigherShiftStoreTurnChoice

/-!
Operand changes need only the two disjoint masks on the input
strip. The common continuation can be the endless register motion.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt read_injective)
open LampStop.Borrow (Reads)
open LampStop.Borrow.Plate (Band band isolate)
open Fan (Supply prepend leftRead)
open Word (Line)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

variable {x y : Row} {p : Int} {f : Tape} {a b c d e : Bool}

theorem resupply {v : List Digit} (h : Reads x (p-1) 0 v)
    (l : readAt (run x v.length) (p-↑v.length-1)=f) : Supply x p v f := by
  unfold Supply
  funext i
  by_cases g : i<v.length
  · rw [prepend,dif_pos g]
    simpa only [Nat.zero_add] using h _ g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  have z := congrFun l k
  rw [show p-↑v.length-1=p-1-↑v.length by omega,LampStop.Borrow.later] at z
  rw [prepend,dif_neg (by omega),Nat.add_sub_cancel_left,z]

theorem replacePlate {n r s : Nat}
    (h : Supply x p (LampStop.Borrow.Plate.word n r) f)
    (v : Band y p n s)
    (g : ∀i,2*n≤i → LampStop.Borrow.Plate.cell x p i=LampStop.Borrow.Plate.cell y p i)
    (l : LampStop.Borrow.Plate.quiet n r s=true) :
    Supply y p (LampStop.Borrow.Plate.word n s) f := by
  have q := isolate (band h.first) v g l
  have j : ∀i<p-↑n,run x n i=run y n i := by
    intro i e
    have z := q (p-↑n-1-i).toNat
    rw [LampStop.Borrow.Plate.cell,LampStop.Borrow.Plate.cell,show p-↑n-1-↑(p-↑n-1-i).toNat=i by omega] at z
    exact z
  have k := h.later
  rw [LampStop.Borrow.Plate.word_length,leftRead j] at k
  apply resupply v.read
  rwa [LampStop.Borrow.Plate.word_length]

def install (x : Row) (p : Int) (a b : Bool) : Row := fun i=>
  if p-30≤i ∧ i<p then (operand a b).testBit (p-1-i).toNat else x i

theorem revised (h : Line x p (false,c) (program a b f)) (d e : Bool) :
    Line (install x p d e) p (false,c) (program d e f) := by
  have k : Band (install x p d e) p 15 (operand d e) := by
    intro i g;rw [LampStop.Borrow.Plate.cell,install,if_pos (by omega),show (p-1-(p-1-↑i)).toNat=i by omega]
  have u : Supply x p (LampStop.Borrow.Plate.word 15 (operand a b)) (prepend close f) := h.supply
  refine ⟨?_,replacePlate u k ?_ (isolated ..)⟩
  · rw [install,install,if_neg (by omega),if_neg (by omega),h.pair]
  intro i g;rw [LampStop.Borrow.Plate.cell,LampStop.Borrow.Plate.cell,install,if_neg (by omega)]

def setup (p : Int) (a b c : Bool) (f : Tape) := Fan.entry p c (program a b f)

theorem seed (p : Int) (a b c : Bool) (f : Tape) :
    Line (setup p a b c f) p (false,c) (program a b f) := by
  refine ⟨?_,Fan.entrance ..⟩
  simp [setup,Fan.entry,show p≠p+1 by omega,show ¬p+1<p by omega]

theorem fields (p : Int) (a b c : Bool) (f : Tape) :
    setup p a b c f (p+1)=c ∧ Band (setup p a b c f) p 15 (operand a b) := by
  have g := seed p a b c f
  have k : Supply (setup p a b c f) p (code a b) (prepend close f) := g.supply
  exact ⟨(Prod.mk.inj g.pair).2,band k.first⟩

theorem only (p : Int) (a b c d e : Bool) (f : Tape) :
    setup p d e c f=install (setup p a b c f) p d e := by
  have h := seed p d e c f
  have g := revised (seed p a b c f) d e
  funext i
  by_cases l : i<p
  · exact read_injective (h.supply.trans g.supply.symm) i (by omega)
  rw [install,if_neg (by omega),setup,setup,Fan.entry,Fan.entry,if_neg l,if_neg l]

theorem forever (h : Line x p (false,c) (program a b supply)) :
    Live (run x 21) (p-21) (number a (signed a b c)) := by
  have z : ∀u v : Bool,(number u v).testBit 0=u ∧ (number u v).testBit 1=v := by decide +kernel
  rw [Live,(z a _).1,(z a _).2]
  exact execute h

theorem sourcePeriod (h : Line x p (false,c) (program a b supply)) :
    Diagonal.Packets.Spatial.Repeats x (p-65) (2^68) := by
  have k := forever h
  have z := k.next
  unfold Live at k z
  apply Diagonal.Packets.Spatial.Determined.repeats (w:=68)
  apply Diagonal.Packets.Spatial.determines (d:=22) (s:=21) (t:=34) (by decide) (by decide)
  intro i l
  have g := Diagonal.Packets.read_equal (z.stock.trans k.stock.symm) (i+34) (by omega)
  rw [←run_add,show i+34-(p-21-9-1)+(p-21-1)=i+22+21 by omega] at g
  exact g

theorem common (p : Int) : ∃s q : Nat,0<q ∧ s+q≤2^68 ∧
    (∀a b c i,i≤p-65-↑s → setup p a b c supply (i-↑q)=setup p a b c supply i) ∧
      ∀a b c i,p+1<i → setup p a b c supply i=false := by
  obtain ⟨s,q,l,d,u⟩ := sourcePeriod (seed p false false false supply)
  refine ⟨s,q,l,d,?_,?_⟩
  · intro a b c i g
    have z := u i g
    rw [only p false false c a b,install,install,if_neg (by omega),if_neg (by omega)]
    rw [setup,Fan.entry,Fan.entry,if_pos (by omega),if_pos (by omega)] at z ⊢
    exact z
  intro a b c i g;rw [setup,Fan.entry,if_neg (by omega),if_neg (by omega)]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
