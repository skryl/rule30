import Rule30.BobbinWeftRig

/-! Time frames for the common queue and the detector. The physical
trigger is over before the *next* launch after the accepting X write.
The report is later than the actual empty launch. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Queue.Binary (age body)
set_option Elab.async false
set_option maxRecDepth 12000

private theorem trigger {b : Board} (a : b.flip=false) (k : b.k=3*b.size) :
    b.trigger=b.unit*(9+16*b.size)+2 := by
  rw [Board.trigger,Board.land,Board.release,a,b.duration.2,k,Nat.mul_comm 4 b.unit,
    ←Nat.mul_add]
  simp only [Bool.toNat_false]
  congr 2
  omega

private theorem notice (b : Board) : 30*b.trigger≤b.due := by
  unfold Board.due Copper.GuardCompact.due Copper.GuardCompact.links Copper.GuardCompact.bound
  omega

private theorem short {b : Board} (a : b.flip=false) (k : b.k=3*b.size) :
    b.rate*age (b.index+b.width+6) []<b.due := by
  have g := notice b
  rw [trigger a k,Nat.mul_add b.unit 9 _,Nat.mul_comm 16 _,←Nat.mul_assoc] at g
  have := b.enough
  rw [age,Nat.pow_add,Nat.pow_add,body]
  change b.rate*(b.scale*b.size*64*5)<_
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
  change b.unit*b.size*64*5<_
  omega

private theorem long {b : Board} {w : Word} (a : b.flip=false) (k : b.k=3*b.size)
    (v : w.length=b.width+4) :
    b.trigger+72<b.rate*age (b.index+1) w := by
  have e := (Queue.Binary.bounds w).1
  rw [v,Nat.pow_add] at e
  have d : 16*b.size≤body w+1 := by
    change b.size*16≤_ at e
    omega
  have ne : 0<b.size := Nat.two_pow_pos _
  have y := Nat.mul_le_mul_left b.unit
    (show 9+16*b.size+5≤2*(2*body w+5) by omega)
  have := b.enough
  rw [Nat.mul_add _ _ 5] at y
  rw [trigger a k,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_assoc b.rate]
  change _<b.unit*_
  omega

variable (p : Task) (x y : Word)

theorem dateEq {i : Nat} (h : active p x y i) :
    date p x y i=(rig p x y.length).rate*age i (line source (seed p x y) i) := by
  have g := (Queue.Binary.reaches ((rig p x y.length).initialAge (seed p x y)) h).2.1
  change Copper.GuardDuet.Board.epoch (seed p x y)+
    (rig p x y.length).stamp (seed p x y) i=age _ _ at g
  rw [date,Board.commandAt,g]
  rfl

theorem before (a : p.accept x=true) :
    date p x y (endAt p x.length y.length)<(rig p x y.length).due := by
  rw [dateEq _ _ _ (through _ _ _ (Nat.le_refl _)),(last _ _ _ _).mpr ⟨a,Nat.le_refl _⟩]
  exact short (b:=rig p x y.length) rfl rfl

theorem fired (a : p.accept x=true) :
    (rig p x y.length).trigger+72<date p x y (index p x.length y.length+1) := by
  have e := sourceHit p x y
  rw [a] at e
  rw [dateEq _ _ _ (through _ _ _ (by unfold endAt;omega)),firstWrite e.positive,fields]
  refine long (b:=rig p x y.length) rfl rfl ?_
  rw [List.length_append,zeros,copies.length]
  change 1*(capacity p.fields.length-1)+5=capacity p.fields.length+4
  unfold capacity
  omega

theorem witness : (rig p x y.length).Witness (seed p x y) := by
  refine ⟨matched p x y,?_,?_⟩
  · intro i z
    rw [(labels _ _ _).1]
    exact ((last p x y i).mp z).1
  intro z
  rw [(labels _ _ _).1] at z
  exact ⟨_,through p x y (Nat.le_refl _),(last _ _ _ _).mpr ⟨z,Nat.le_refl _⟩,before _ _ _ z⟩

end Rule30.ForwardLoom.Bobbin.Weft
