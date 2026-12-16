import Rule30.QuickLibrarySteerPicketTable

namespace Rule30.Quick.Seven.Library.Steer.Picket
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

structure Node (x : Row) (d : Nat) : Prop where
  head : Head x
  word : ∃p : Nat × Nat,listed p d=true ∧ Has x 0 p.1 p.2

variable {x : Row} {d : Nat}

theorem Node.move (h : Node x d) :
    x 2=decide (d≠0) ∧ (d≠0 → Node (run x 4) (tail d)) := by
  obtain ⟨p,u,v⟩ := h.word
  simp only [listed,List.any_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨q,k,s⟩,l,rfl,rfl⟩ := u
  have g := List.all_eq_true.mp checked _ l
  simp only [ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  have b := (v 2 g.1.1).symm.trans g.1.2
  refine ⟨b,?_⟩
  intro f
  obtain ⟨a,c⟩ := g.2.resolve_left f
  obtain ⟨y,e,r⟩ := Cone.variableChoices (h.head.data v) a
  have z := c y e
  rw [show (-4:Int)+↑(4:Nat)=0 by decide,show min y.1 p.1=y.1 by omega] at r
  rw [decide_eq_true f] at b
  exact ⟨h.head.next b,y,z.2,r⟩

theorem Node.tripAt (h : Node x d) (e : d<255) : trip x d := by
  induction d generalizing x with
  | zero => exact ⟨fun k l => by omega,h.move.1⟩
  | succ d ih =>
    have g := h.move.2 (by omega)
    rw [tail,if_neg (by omega),Nat.add_sub_cancel] at g
    exact trip.prev (h.move.1.trans (decide_eq_true (by omega))) (ih g (by omega))

theorem Node.never (h : Node x 255) (m : Nat) : quiet x m := by
  intro k unused
  clear unused
  have a : Node (run x (4*k)) 255 := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Nat.mul_succ,run_add]
      exact ih.move.2 (by decide)
  exact a.move.1

def setPin (x : Row) (e : Bool) : Row := fun i => if i=9 then x i ^^ e else x i

theorem Head.edit (h : Head x) (e : Bool) : Head (setPin x e) := by
  intro i l
  rw [setPin,if_neg (by omega),h i l]

theorem changed {p : Nat × Nat} {e : Bool}
    (a : Has x 0 p.1 (toggle p e).2) : Has (setPin x e) 0 p.1 p.2 := by
  intro i l
  have g := a i l
  simp only [toggle,Nat.testBit_xor] at g
  rw [setPin,←g]
  by_cases u : i=9
  · subst i
    rw [if_pos (by decide)]
    cases e <;> cases p.2.testBit 9 <;> rfl
  rw [if_neg (by omega)]
  cases e
  · simp
  change p.2.testBit i=(p.2.testBit i ^^ (2^9:Nat).testBit i)
  rw [Nat.testBit_two_pow];simp [u,Ne.symm u]

structure Loaded (x : Row) (s a b : Bool) : Prop where
  head : Head x
  data : Has x 0 26 (code s a b)

variable {s a b : Bool}

theorem Loaded.begin (h : Loaded x s a b) (e : Bool) :
    x 2=true ∧ x 9=true ∧ x 12=a ∧ x 13=(s && b) ∧ run x 4 9=pin s a b ∧
      Node (setPin (run x 4) e) (wait s a b e) := by
  have g := openCheck s a b e
  simp only [beginCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  obtain ⟨⟨⟨f,m,n,u⟩,v⟩,c⟩ := g
  have q : x 2=true := (h.data 2 (by decide)).symm.trans f
  refine ⟨q,(h.data 9 (by decide)).symm.trans m,(h.data 12 (by decide)).symm.trans n,
    (h.data 13 (by decide)).symm.trans u,?_⟩
  obtain ⟨p,l,z⟩ := Cone.variableChoices (h.head.data h.data) v
  obtain ⟨y,yl,rfl⟩ := List.mem_map.mp l
  obtain ⟨⟨small,big,k⟩,r⟩ := c y yl
  rw [show (-4:Int)+↑(4:Nat)=0 by decide,show (toggle y e).1=y.1 by rfl,
    show min y.1 26=y.1 by omega] at z
  exact ⟨(z 9 small).symm.trans k,(h.head.next q).edit e,y,r,changed z⟩

end Rule30.Quick.Seven.Library.Steer.Picket
