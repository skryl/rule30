import Rule30.BobbinLogicTailPrimeEpochSwitchPath

/-!
A signed count on the first two higher digits. At a fixed gate of
the zero-test cycle the two payload sites 7 and 9 compute a signed
step in 26 ticks. The result is exactly the next input 16 commands
after the start. Site 8 is initialized to the direction independently
of the two digits. At the gate it carries the current low bit XOR
the direction. All sites beyond the two digits are free.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

def stage (k : Nat) := 14+16*k
def pair (s : Tape) : Pair := (s 7,s 9)
private def two (s : Tape) : Tape := fun i =>
  s (i+4) ^^ ((s (i+2) == s (i+3)) && (s (i+1) || s i))
private def beat (w : Nat) := Repeat.manyBits clock.reverse (packet w) >>> 23

private def Law (down : Bool) (x y z : Tape) :=
  x 8=(x 7 ^^ down) ∧
  two x 3=(!x 7) ∧ two x 4=(!down) ∧ two x 5=x 9 ∧
  two (two x) 1=(two x 5 ^^ (two x 3 == two x 4)) ∧
  two y 3=two x 3 ∧ two y 5=(!two (two x) 1) ∧
  (two y 3,two y 5)=count down (pair x) ∧ pair z=(two y 3,two y 5)

private theorem table : ∀ (d : Bool) (k : Fin 4),
    let w := image d (stage k.val)
    Law d w.testBit (beat w).testBit (image d (stage k.val+16)).testBit := by
  unfold Law
  decide +kernel

private theorem check (d : Bool) (k : Nat) :
    let w := image d (stage k)
    Law d w.testBit (beat w).testBit (image d (stage k+16)).testBit := by
  have a := table d ⟨k%4,by omega⟩
  simpa only [image,stage,show (14+16*(k%4))%64=(14+16*k)%64 by omega,
    show (14+16*(k%4)+16)%64=(14+16*k+16)%64 by omega] using a

private theorem shorter {n : Nat} {s u : Tape} (h : Same (n+4) s u) :
    Same n (two s) (two u) := by
  intro i l
  rw [two,two,h _ (by omega : i+4<n+4),h _ (by omega : i+2<n+4),
    h _ (by omega : i+3<n+4),h _ (by omega : i+1<n+4),h _ (by omega : i<n+4)]

private theorem apply_law {x y z a b c : Tape} {d : Bool}
    (l : Same 10 x a) (m : Same 10 y b) (r : Same 10 z c) (h : Law d a b c) :
    Law d x y z := by
  have p := shorter (n:=6) l
  have q := shorter (n:=6) m
  have t := shorter (n:=2) p
  unfold Law pair
  rw [l 8 (by decide),l 7 (by decide),l 9 (by decide),
    t 1 (by decide),p 3 (by decide),p 4 (by decide),p 5 (by decide),
    q 3 (by decide),q 5 (by decide),r 7 (by decide),r 9 (by decide)]
  exact h

variable {s : Tape}

private theorem first_beat {j w : Nat} (h : Same 10 (visit false s j) w.testBit) :
    Same 10 (data false s (time j+24)) (beat w).testBit := by
  have a : data false s (time j+24)=drop (age 1 (load false (visit false s j))) 23 := by
    rw [restart,←compose,←Cascade.launched]
    funext i
    rw [data,time,show 12288*j+24=24*(1+512*j) by omega,drop,Cascade.data,stateAt,
      drop,Grid.Revisit.Visit.Three.western,show 37+i=14+(23+i) by omega]
    rfl
  rw [a]
  intro i l
  have e := fillLocalMany (assemble h) clock.reverse (23+i) (by omega)
  rw [Repeat.many_ok] at e
  rw [beat,Nat.testBit_shiftRight]
  exact e

private theorem action (h : read s=initial false) (k : Nat) :
    Law (s 8) (visit false s (stage k)) (data false s (time (stage k)+24))
      (visit false s (stage (k+1))) := by
  have a := path h (stage k)
  have b := path h (stage (k+1))
  rw [show stage k+16*offset s=stage (k+offset s) by unfold stage;omega] at a
  rw [show stage (k+1)+16*offset s=stage (k+offset s)+16 by unfold stage;omega] at b
  exact apply_law a (first_beat a) b (check (s 8) (k+offset s))

private theorem twice (s : Tape) (t i : Nat) :
    data false s (t+2) (i+4)=two (data false s t) i := by
  have e : ∀a b c d e : Bool,
      ((e ^^ (d || c)) ^^ ((d ^^ (c || b)) || (c ^^ (b || a)))) =
      (e ^^ ((c == d) && (b || a))) := by decide
  rw [drift _ _ (t+1) (i+2),drift _ _ t (i+2),drift _ _ t (i+1),drift _ _ t i]
  exact e _ _ _ _ _

private theorem four_ticks (s : Tape) (t : Nat) :
    data false s (t+4) 9=two (two (data false s t)) 1 := by
  rw [twice s (t+2) 5,two,twice s t 5,twice s t 3,twice s t 4,twice s t 2,twice s t 1]
  rfl

/-- All dates and sites are fixed. The two updated digits at tick 26
    are used unchanged as the next pair. -/
theorem signed (h : read s=initial false) (k : Nat) :
    let t := time (stage k)
    let x := data false s t
    let y := data false s (t+2)
    let z := data false s (t+26)
    Pulse s false false false (12+16*k) ∧
    x 8=(x 7 ^^ s 8) ∧
    y 7=(!x 7) ∧ y 8=(!s 8) ∧ y 9=x 9 ∧
    data false s (t+3) 8=(y 8 ^^ y 7) ∧
    data false s (t+4) 9=(y 9 ^^ (y 7 == y 8)) ∧
    z 7=y 7 ∧ z 9=(!data false s (t+4) 9) ∧
    pair z=count (s 8) (pair x) ∧ pair (visit false s (stage (k+1)))=pair z := by
  have p : Pulse s false false false (12+16*k) := pulse h false false k
  have g := consume p
  dsimp only at g
  rw [show 12+16*k+2=stage k by unfold stage;omega,if_pos rfl] at g
  dsimp only
  refine ⟨p,?_⟩
  unfold pair
  rw [twice s (time (stage k)) 3] at g
  rw [twice s (time (stage k)) 4] at g
  rw [four_ticks,twice s (time (stage k)) 3,twice s (time (stage k)) 4,
    twice s (time (stage k)) 5,twice s (time (stage k)+24) 3,twice s (time (stage k)+24) 5]
  obtain ⟨a,b,c,d,e,f,i,j,l⟩ := action h k
  exact ⟨a,b,c,d,g,e,f,i,j,l⟩

theorem direction (h : read s=initial false) (k : Nat) :
    let n := fun j => number (pair (visit false s (stage j)))
    n (k+1)=(n k + (if s 8 then 3 else 1))%4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b⟩ := signed h k
  exact (congrArg number (b.trans a)).trans (count_mod _ _)

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
