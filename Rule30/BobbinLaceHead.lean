import Rule30.BobbinLaceDate
import Rule30.ForwardLoomBobbinTwinRead

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option Elab.async false

/-! Locate the two live writes after the original row and its
first generation have both passed. A changes B's command phase. -/
open HiddenTile.Ivy.Fifo (table)
variable (p v : Pairs) (a b : Bool)

def leftOf (p : Pairs) := printed (p.flatMap block)
def locate (p u : Pairs) := secondEnd u + (leftOf p).length
def tag (p v : Pairs) (a b : Bool) := p++(a,b)::v
def shift (a : Bool) := 3+4*a.toNat

theorem key : (leftOf p).length%5=0 := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨x,z⟩ := y
    rw [leftOf,List.flatMap_cons,printed,List.flatMap_append,List.length_append,
      ←printed,←printed,←leftOf,Nat.add_mod,ih]
    cases x <;> cases z <;> rfl

theorem window :
    line source (start (tag p v a b)) (secondEnd (tag p v a b))=
      leftOf p++(printed (block (a,b))++printed (code v)) := by
  rw [written,tag,code,List.flatMap_append,List.flatMap_cons,List.append_assoc,
    List.append_assoc,printed,List.flatMap_append,List.flatMap_append]
  rfl

theorem slot (x y : Bool) :
    let w := printed (block (x,y))
    2<w.length ∧ w[2]?.getD false=x ∧
    shift x<w.length ∧ w[shift x]?.getD false=y := by
  cases x <;> cases y <;> decide +kernel

def front (u : Pairs) (j : Nat) (x : Bool) :=
  ∃ t,line source (start u) j=x::t

theorem field (r : Nat) (x : Bool) (h : r<(printed (block (a,b))).length)
    (e : (printed (block (a,b)))[r]?.getD false=x) :
    let u := tag p v a b
    front u (locate p u+r) x := by
  dsimp only
  have c := window p v a b
  rw [←List.append_assoc] at c
  obtain ⟨d,f⟩ := offset _ _ _ _ ((leftOf p).length+r) c (by rw [List.length_append];omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,e] at f
  rw [front,locate,Nat.add_assoc]
  cases z : line _ _ _ with
  | nil => exact (d z).elim
  | cons y w =>
    rw [z] at f
    exact ⟨w,congrArg (· :: w) f⟩

theorem both :
    let u := tag p v a b
    front u (locate p u+2) a ∧ front u (locate p u+shift a) b :=
  ⟨field p v a b _ _ (slot a b).1 (slot a b).2.1,
   field p v a b _ _ (slot a b).2.2.1 (slot a b).2.2.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace
