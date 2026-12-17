import Rule30.GridDelayFiveRegenerate

/-!
At a fixed local marker every 512 ticks, three generated taps
are an ordinary binary count. A fourth digit requires a Boolean
correction, or a single raw read at a fixed offset of 35 ticks.
-/
namespace Rule30.Grid.DelayWord.Five.Serial
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)

def data (n : Nat) : Nat :=
  match n with
  | 0 => 0x00
  | 1 => 0x8c
  | 2 => 0x69
  | 3 => 0xc3
  | 4 => 0x1d
  | 5 => 0x93
  | 6 => 0x71
  | 7 => 0xd8
  | 8 => 0x01
  | 9 => 0x8d
  | 10 => 0x68
  | 11 => 0xc2
  | 12 => 0x1c
  | 13 => 0x92
  | 14 => 0x70
  | _ => 0xd9

def word (n : Nat) := 0x1f0000000+data (n%16)
def seen (x : Row) := armed x (-22)
def tick (m : Nat) := frame seed (512*m)
def Present (x : Row) (m : Nat) := Strip x (-29) 33 (word m) ∧ Pulse.Blank x 3
def number (d p z w : Bool) := d.toNat+2*p.toNat+4*z.toNat+8*w.toNat
def high (y : Row) :=
  y (-29) ^^ y (-23) ^^ y (-25) ^^ (y (-24) && y (-25))
def count (y : Row) := number (y (-22)) (y (-23)) (y (-25)) (high y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem computed : ∀ j : Fin 16,
    let x := word j.val
    x<2^33 ∧ evolved 512 x=word (j.val+1) ∧
    x.testBit 5=(x.testBit 6 && !(x.testBit 7)) ∧
    let highBit := x.testBit 0 ^^ x.testBit 6 ^^ x.testBit 4 ^^ (x.testBit 5 && x.testBit 4)
    number (x.testBit 7) (x.testBit 6) (x.testBit 4) highBit=j.val ∧
      (evolved 35 x).testBit 0=highBit := by
  decide +kernel

theorem reduce (m : Nat) : word (m%16)=word m := by simp [word]

theorem start : Present seed 0 := by
  have p : ∀ j : Fin 33,seed (-29+↑j.val)=(word 0).testBit j.val := by decide +kernel
  exact ⟨fun i l => p ⟨i,l⟩,Five.start.2⟩

theorem extend {x : Row} {m : Nat} (h : Present x m) (n : Nat) :
    Strip x (-29) n (word m) := by
  have d := (computed ⟨m%16,by omega⟩).1
  rw [reduce] at d
  intro j _
  by_cases b : j<33
  · exact h.1 _ b
  rw [h.2 _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem glimpse {x : Row} {m : Nat} (h : Present x m) (t : Nat) :
    Strip (frame x t) (-29) 33 (evolved t (word m)) := by
  have p := Receiver.cone (extend h (33+2*t)) t
  rwa [Nat.add_sub_cancel] at p

theorem next {x : Row} {m : Nat} (h : Present x m) : Present (frame x 512) (m+1) := by
  have d := (computed ⟨m%16,by omega⟩).2.1
  dsimp only at d
  rw [reduce,show word (m%16+1)=word (m+1) by
    unfold word;rw [show (m%16+1)%16=(m+1)%16 by omega]] at d
  exact ⟨by rw [←d];exact glimpse h _,Pulse.front h.2 _⟩

theorem forever (m : Nat) : Present (tick m) m := by
  induction m with
  | zero => rw [tick,Nat.mul_zero,Ruler.origin];exact start
  | succ n ih =>
    rw [tick,Nat.mul_succ,Ruler.add]
    exact next ih

theorem read (m : Nat) :
    let y := tick m
    y (-24)=(y (-23) && !(y (-22))) ∧ count y=m%16 ∧ frame y 35 (-29)=high y := by
  have h := forever m
  have d := (computed ⟨m%16,by omega⟩).2.2
  dsimp only at d
  rw [reduce] at d
  let x := tick m
  change x (-29+↑(5:Nat))=(x (-29+↑(6:Nat)) && !(x (-29+↑(7:Nat)))) ∧
    number (x (-29+↑(7:Nat))) (x (-29+↑(6:Nat))) (x (-29+↑(4:Nat)))
      (x (-29+↑(0:Nat)) ^^ x (-29+↑(6:Nat)) ^^ x (-29+↑(4:Nat)) ^^
      (x (-29+↑(5:Nat)) && x (-29+↑(4:Nat))))=m%16 ∧
    frame x 35 (-29+↑(0:Nat))=(x (-29+↑(0:Nat)) ^^ x (-29+↑(6:Nat)) ^^
      x (-29+↑(4:Nat)) ^^ (x (-29+↑(5:Nat)) && x (-29+↑(4:Nat))))
  unfold x
  rw [h.1 5 (by decide),h.1 6 (by decide),h.1 7 (by decide),h.1 4 (by decide),
    h.1 0 (by decide),glimpse h 35 0 (by decide)]
  exact d

def site (j : Fin 4) : Int :=
  if j.val=0 then -22 else if j.val=1 then -23 else if j.val=2 then -25 else -29

theorem address (j : Fin 4) : tap (6+j.val)=site j := by
  have z : ∀ (k : Fin 4) (a : Fin 33),
      let v := (word (2^k.val)).testBit a.val
      let w := (word 0).testBit a.val
      (-29+↑a.val=site k → v≠w) ∧ (site k< -29+↑a.val → v=w) := by decide +kernel
  have b : -29≤site j ∧ site j≤-22 := (show ∀ j,-29≤site j ∧ site j≤-22 by decide) j
  have g := forever (2^j.val)
  apply (rays (6+j.val)).unique
  rw [Nat.pow_add,←Nat.mul_assoc]
  change Rightmost (tick (2^j.val)) seed (site j)
  constructor
  · let n := (site j+29).toNat
    have q := (z j ⟨n,by unfold n;omega⟩).1 (by dsimp [n];omega)
    rw [←g.1 n (by unfold n;omega),←start.1 n (by unfold n;omega),
      show (-29:Int)+↑n=site j by unfold n;omega] at q
    exact q
  intro i l
  by_cases h : 3<i
  · exact (g.2 i h).trans (start.2 i h).symm
  let n := (i+29).toNat
  have q := (z j ⟨n,by unfold n;omega⟩).2 (by dsimp [n];omega)
  rw [←g.1 n (by unfold n;omega),←start.1 n (by unfold n;omega),
    show (-29:Int)+↑n=i by unfold n;omega] at q
  exact q

theorem positions : tap 6= -22 ∧ tap 7= -23 ∧ tap 8= -25 ∧ tap 9= -29 :=
  ⟨address 0,address 1,address 2,address 3⟩

theorem marker (t : Nat) : seen (frame seed t) ↔ t%512=0 := by
  rw [seen,←positions.1,timing]
  change (∃ m,t=512*m) ↔ _
  exact ⟨by rintro ⟨m,rfl⟩;omega,fun h => ⟨t/512,by omega⟩⟩

end Rule30.Grid.DelayWord.Five.Serial
