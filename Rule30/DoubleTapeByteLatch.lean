import Rule30.DoubleTapeByteLatchTable

/-! On the second row the one physical flag at ray 200 is sufficient
to select hold or signed update. The two halves of the surrounding
infinite row beyond the 108-cell band may be replaced arbitrarily. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
open Ruler

def Latch (y : Row) (p a b c d e f g h : Bool) :=
  Fits y 94 106 (waiting p a b c d e f g h) ∧ y 201=true

def observe (y : Row) :=
  read (frame y 10)+8*(frame y 18 168).toNat+16*(frame y 29 148).toNat+
    32*(frame y 41 128).toNat+64*(frame y 48 116).toNat+128*(frame y 61 94).toNat

variable {x y : Row} {n : Nat} {p a b c d e f g h : Bool}

theorem Ready.latch (s : Ready x n p a b c d e f g h) :
    Latch (frame x 1) p a b c d e f g h := by
  obtain ⟨u,v,_,z⟩ := s.1.1.1.bits
  have last : Fits x 200 2 1 := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u
    exact v
  have bound : code p a b c<2^20 := by cases p <;> cases a <;> cases b <;> cases c <;> decide
  have hi := s.1.1.2.join last bound
  have mid := s.1.2.join hi (Ripple.opening _ _ _ _).1
  have all : Fits x 94 (2+106) (start p a b c d e f g h) :=
    s.2.join mid (opening _ _ _).1
  refine ⟨all.next,?_⟩
  rw [tick,v,show (201:Int)+2=203 by decide,z,Bool.or_true]
  rfl

theorem Latch.high (s : Latch y p a b c d e f g h) :
    Fits y 200 2 ((y 200).toNat+2) := by
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change y 200=((y 200).toNat+2).testBit 0
    cases y 200 <;> decide
  change y 201=((y 200).toNat+2).testBit 1
  rw [s.2]
  cases y 200 <;> decide

theorem Latch.start (s : Latch y p a b c d e f g h) :
    (launch p a b c d e f g h (y 200)).Has y 94 :=
  s.1.join s.high (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : mask 106<2^106))

private theorem tail (y : Row) : ∃ v : Fin 32, Fits y 202 5 v.val := by
  let empty : Class := ⟨0,1,0⟩
  have g : Guard empty y 202 := ⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  obtain ⟨v,fit⟩ := g.extend 5
  have eq : empty.extend v.val=v.val := by simp [empty,Class.extend,Class.word,mask]
  rw [eq] at fit
  exact ⟨v,fit⟩

theorem Latch.low (s : Latch y p a b c d e f g h) :
    frame y 10 186=(a ^^ y 200) := by
  have t : Fits y 186 14 (lead p a) := by
    intro i hi
    rw [←justHigh p a b c d e f g h,Nat.testBit_shiftRight,
      show (186:Int)+i=94+↑(92+i:Nat) by omega]
    exact s.1 _ (by omega)
  have bound := capBound p a (y 200)
  have head : Fits y 186 16 (cap p a (y 200)) := t.join s.high bound.1
  obtain ⟨v,fit⟩ := tail y
  have all : (Band.mk 21 (cap p a (y 200) ||| (v.val <<< 16))).Has y 186 :=
    head.join fit bound.2
  exact (all.run 10).showBit (k:=0) (bit:=a ^^ y 200) (firstBit p a (y 200) v)

set_option maxHeartbeats 2000000 in
private theorem unpack (p a b c d e f g h r : Bool) :
    let z := (number a b c d e f g h+addend p r)%256
    raw (a ^^ r) (z.testBit 1) (z.testBit 2)+8*(z.testBit 3).toNat+
      16*(z.testBit 4).toNat+32*(z.testBit 5).toNat+64*(z.testBit 6).toNat+
      128*(z.testBit 7).toNat=z := by
  decide +revert +kernel

private theorem take {w : Band} {z : Nat} {i k t : Nat}
    (l : w.Has y 94) (f : (w.after t).Shows i (z.testBit k)) :
    frame y t (94+i)=z.testBit k :=
  (l.run t).showBit f

set_option maxHeartbeats 600000 in
theorem Latch.fire (s : Latch y p a b c d e f g h) :
    observe y=(number a b c d e f g h+addend p (y 200))%256 := by
  let z := (number a b c d e f g h+addend p (y 200))%256
  obtain ⟨r1,r2,r3,r4,r5,r6,r7⟩ := flagTable p a b c d e f g h (y 200)
  have x1 : frame y 10 183=z.testBit 1 := take (i:=89) (k:=1) (t:=10) (z:=z) s.start r1
  have x2 : frame y 10 180=z.testBit 2 := take (i:=86) (k:=2) (t:=10) (z:=z) s.start r2
  have x3 : frame y 18 168=z.testBit 3 := take (i:=74) (k:=3) (t:=18) (z:=z) s.start r3
  have x4 : frame y 29 148=z.testBit 4 := take (i:=54) (k:=4) (t:=29) (z:=z) s.start r4
  have x5 : frame y 41 128=z.testBit 5 := take (i:=34) (k:=5) (t:=41) (z:=z) s.start r5
  have x6 : frame y 48 116=z.testBit 6 := take (i:=22) (k:=6) (t:=48) (z:=z) s.start r6
  have x7 : frame y 61 94=z.testBit 7 := take (i:=0) (k:=7) (t:=61) (z:=z) s.start r7
  rw [observe,read,s.low,x1,x2,x3,x4,x5,x6,x7]
  exact unpack p a b c d e f g h (y 200)

/-- Replace arbitrary material outside the program. Its only
variable control input at this time is the single cell y 200. -/
theorem Ready.launch (s : Ready x n p a b c d e f g h)
    (eq : ∀ j, 94≤j → j<200 → y j=frame x 1 j) (top : y 201=true) :
    observe y=(old x+addend p (y 200))%256 := by
  have l : Latch y p a b c d e f g h :=
    ⟨fun i hi => (eq _ (by omega) (by omega)).trans (s.latch.1 i hi),top⟩
  rw [s.open,l.fire]

theorem Ready.forceFlag (s : Ready x n p a b c d e f g h) (r : Bool) :
    observe (setRay (frame x 1) 200 r)=(old x+addend p r)%256 := by
  have l := s.launch (y:=setRay (frame x 1) 200 r)
    (fun j _ hi => if_neg (by omega)) s.latch.2
  rwa [show setRay (frame x 1) 200 r 200=r by exact if_pos rfl] at l

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped.Ripple.Byte
