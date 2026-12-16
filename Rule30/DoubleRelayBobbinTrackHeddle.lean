import Rule30.CompassQueueFlareBase

/-! A stationary raw port with no guard on the register or any
other cell to its east. The same strict west is back every eleven
ticks. All six gate inputs will be read from one actual column. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
set_option Elab.async false

/-- Sites -3 through 1 are 10001, in increasing site order. -/
def Ready (x : Row) := Base x (-3) 96 ∧ word x (-3) 3=1 ∧ x 0=false ∧ x 1=true

def install (x : Row) : Row := fun i =>
  if i< -3 then bit (99+i) else if i<2 then decide (i= -3 ∨ i=1) else x i

theorem armed (x : Row) : Ready (install x) := by
  constructor
  · intro i l
    rw [install,if_pos l,show 99+i=96+(i- -3) by omega]
  exact ⟨rfl,rfl,rfl⟩

def pad (i : Nat) : Nat := [1,2,2,2,2,3,1,6,3,4,7][i]!

/-- Masks on sites 0 through 5. Only the first two cells are
restricted on entry. Each transition allows both new eastern bits. -/
def mask : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x8888088888080888
  | 2 => 0x2220022222020222
  | 3 => 0xa808a0288820a028
  | 4 => 0x2022222220222222
  | 5 => 0xa828a02888202028
  | 6 => 0x2020222220202222
  | 7 => 0xa028a02880202028
  | 8 => 0x1010101110101011
  | 9 => 0x4041404100404041
  | 10 => 0x406040602040406
  | _ => 0

structure On (x : Row) (i : Nat) : Prop where
  base : Base x (-3) (96+39*↑i)
  fixed : word x (-3) 3=pad i
  tape : (mask i).testBit (word x 0 6)=true

def change (i y : Nat) : Nat :=
  Center.driven y ((pad i).testBit 2)%64

set_option maxHeartbeats 2000000 in
private theorem checked : ∀j : Fin 11,∀z : Fin 128,
    (mask j.val).testBit (z.val%64)=true →
    let k := (j.val+1)%11
    let p := 96+39*(j.val:Int)
    (bit (p-1)=true ∨ (pad j.val).testBit 0=bit p) ∧
    Center.driven (pad j.val+8*(z.val.testBit 0).toNat) (bit (p-1))%8=pad k ∧
    (mask k).testBit (change j.val z.val)=true := by
  decide +kernel

variable {x : Row} {i : Nat}

theorem On.east (h : On x i) : x (-1)=(pad i).testBit 2 := by
  rw [←h.fixed,Center.word_bit _ _ (by decide)]
  rfl

theorem On.evolve (h : On x i) :
    word (Rule30.step x) 0 6=change i (word x 0 7) := by
  have v := Center.Masks.word_next x (-1) 6
  rw [h.east] at v
  exact v

theorem On.next (h : On x i) (l : i<11) :
    On (Rule30.step x) ((i+1)%11) := by
  have e : word x 0 7%64=word x 0 6 := crop ..
  have z := checked ⟨i,l⟩ ⟨word x 0 7,short ..⟩ (by rw [e];exact h.tape)
  dsimp only at z
  constructor
  · have b := h.base.next (d:=false) (by
      rcases z.1 with g|g
      · exact Or.inr (Or.inl g)
      right;right
      rw [←g,←h.fixed,Center.word_bit _ _ (by decide)]
      rfl)
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero] at b
    exact b.phase (by omega)
  · have a := z.2.1
    have v : x (-4)=bit (96+39*↑i-1) := h.base (-4) (by decide)
    have g := Center.Masks.word_next x (-4) 3
    change word (Rule30.step x) (-3) 3=Center.driven (word x (-3) 4) (x (-4))%8 at g
    have b : word x (-3) 4=pad i+8*((word x 0 7).testBit 0).toNat := by
      rw [←h.fixed,Center.word_bit _ _ (by decide)]
      simp [word];omega
    rw [g,b,v,a]
  rw [h.evolve]
  exact z.2.2

theorem start : Ready x ↔ On x 0 := by
  have table : ∀j : Fin 64,(mask 0).testBit j.val=true ↔
      j.val.testBit 0=false ∧ j.val.testBit 1=true := by decide +kernel
  have v := table ⟨word x 0 6,short ..⟩
  dsimp only at v
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at v
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,v.mpr c⟩
  exact fun h => ⟨h.base,h.fixed,v.mp h.tape⟩

theorem Ready.always (h : Ready x) (t : Nat) : On (run x t) (t%11) := by
  induction t with
  | zero => exact start.mp h
  | succ t ih =>
    rw [run,show (t+1)%11=(t%11+1)%11 by omega]
    exact ih.next (by omega)

theorem Ready.returning (h : Ready x) (n : Nat) : Ready (run x (11*n)) := by
  apply start.mpr
  simpa only [show 11*n%11=0 by omega] using h.always (11*n)

theorem Ready.west (h : Ready x) (i : Int) (l : i<2) :
    x i=install x i := by
  by_cases a : i< -3
  · rw [install,if_pos a,h.1 _ a,show 99+i=96+(i- -3) by omega]
  by_cases b : i<0
  · have e := Center.word_bit x (-3) (show (i+3).toNat<3 by omega)
    rw [h.2.1,show (-3+(↑(i+3).toNat:Int))=i by omega] at e
    rw [←e,install,if_neg a,if_pos l]
    rcases (show i= -3 ∨ i= -2 ∨ i= -1 by omega) with rfl|rfl|rfl <;> decide
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact h.2.2.1
  exact h.2.2.2

theorem Ready.replace {y : Row} (h : Ready x) (g : ∀i<2,y i=x i) : Ready y := by
  have f : y=install y := by
    funext i
    by_cases l : i<2
    · rw [g _ l,h.west _ l]
      simp [install,l]
    rw [install,if_neg (by omega),if_neg l]
  rw [f]
  exact armed _

end Rule30.DoubleRelay.Bobbin.Track.Heddle
