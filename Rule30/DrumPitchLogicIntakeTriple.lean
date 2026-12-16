import Rule30.DrumPitchLogicIntakeTripleTable
import Rule30.DrumPitchLogicIntakePair

/-! Three independent eastern inputs cross three successive nine-way
cards on one ordinary Rule 30 orbit. The first two cards accumulate
their inputs in the rear lane. The third card and all later cards
are free choices of the caller. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple
open DrumMirror.Rail (Held shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def program := Pair.start++middle++route

variable (s : Pair.Source) (a c d : Bool) (tail : Row)

def base : Row := fun i =>
  if i<0 then East.west s.script program i else
    if i<6950 then (seed a c d).testBit i.toNat else tail (i-7)

def row := DrumMirror.Rail.shift (base s a c d tail) (-7)
def grid := run (row s a c d tail) 17

theorem frameAt : grid s a c d tail=film (base s a c d tail) := by
  funext i;rw [grid,row,shifted,film,DrumMirror.Rail.shift]

theorem location (k : Nat) (i : Int) : Penta.Tern.frame (grid s a c d tail) k i=
    run (row s a c d tail) (17+39*k) (i-18*(k:Int)) := by
  rw [Penta.Tern.frame,grid,←run_add]

theorem inputs :
    row s a c d tail 15=a ∧ row s a c d tail 54=c ∧ row s a c d tail 92=d :=
  (initial a c d).2

theorem only (u v w : Bool) (i : Int) (h : i≠15) (l : i≠54) (t : i≠92) :
    row s a c d tail i=row s u v w tail i := by
  simp only [row,DrumMirror.Rail.shift,base]
  split
  · rfl
  split
  · have r : (i- -7).toNat≠22 := by omega
    have z : (i- -7).toNat≠61 := by omega
    have k : (i- -7).toNat≠99 := by omega
    simp only [seed,Pair.seed,Nat.testBit_xor,Pair.Source.unchanged r,
      Pair.Source.unchanged z,Pair.Source.unchanged k]
  rfl

theorem exterior (i : Int) (h : 6943≤i) : row s a c d tail i=tail i := by
  rw [row,DrumMirror.Rail.shift,base,if_neg (by omega),if_neg (by omega),show i- -7-7=i by omega]

theorem prepared (m : Nat) :
    Held (base s a c d tail) (Pair.start++(middle++(route++Supply.tape s.script 0 m)))
      6950 (seed a c d) := by
  rw [←List.append_assoc,←List.append_assoc]
  constructor
  · intro i l h
    rw [base,if_pos h]
    exact East.prepared _ s.positive program m i l h
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def Displays (y : Row) (q : Radix.Card) (b r : Bool) :=
  y (-1)=b ∧ y 2=r ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
    ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output q (mk b r) k ∧
      Penta.Tern.lamp y (6*k+3)=Radix.flag q (mk b r) k

theorem displays {y : Row} {ys : List Nat} {q : Radix.Card} {b r : Bool}
    (h : Radix.Ready y ys q (mk b r)) : Displays y q b r := by
  have e := Door.pins h
  rw [(by decide : ∀a b,front (mk a b)=a),(by decide : ∀a b,rear (mk a b)=b)] at e
  exact ⟨e.1,e.2,(Radix.runSlot h).2⟩

theorem firstCard : run (row s a c d tail) 13 9=a ∧ Dark (grid s a c d tail) ∧
    Displays (Penta.Tern.frame (grid s a c d tail) 12) Pair.card a false := by
  have z := prepared s a c d tail 0
  rw [Pair.start,List.append_assoc] at z
  obtain ⟨v,r,t⟩ := selected (x:=base s a c d tail) (a:=a) (b:=false)
    (ys:=Radix.slot Pair.card++(middle++(route++Supply.tape s.script 0 0)))
    ⟨z.tape,z.data.replace (by decide) (initial a c d).1⟩
  rw [frameAt,←place,row,shifted]
  exact ⟨v,t,displays (Radix.enter (c:=Pair.card) r)⟩

theorem afterFirst (m : Nat) :
    Held (stepBy (base s a c d tail) 66) (middle++(route++Supply.tape s.script 0 m))
      5564 (wake a c d) := by
  have t := Window.march (prepared s a c d tail m) Pair.protectedStart
    (by rw [Pair.lengths.1];decide)
  rw [Pair.lengths.1] at t
  exact t

theorem secondCard : Window.Silent (Penta.Tern.frame (grid s a c d tail) 66) 0 54 ∧
    Displays (Penta.Tern.frame (grid s a c d tail) 120) Pair.card c a := by
  have h := afterFirst s a c d tail 0
  rw [middle,List.append_assoc] at h
  have z := Window.sound (n:=54) (x:=stepBy (base s a c d tail) 66)
    (ys:=Radix.slot Pair.card++(route++Supply.tape s.script 0 0))
    ⟨h.tape,fun i l => h.data i (by omega)⟩
    Pair.lengths.2 Pair.protectedRoute (checked a c d).1
  rw [←stepBy_add,place] at z
  rw [frameAt,←place _ 120]
  exact ⟨z.2,displays (Radix.enter (c:=Pair.card) z.1)⟩

theorem afterSecond (m : Nat) :
    Held (stepBy (base s a c d tail) 174) (route++Supply.tape s.script 0 m)
      3296 (deep a c d) := by
  have t := Window.march (afterFirst s a c d tail m) protectedMiddle (by rw [size];decide)
  rw [size,stepBy,←Recurrent.frame_add] at t
  exact t

theorem physical (i : Int) :
    run (row s a c d tail) 6786 (i-3139)=stepBy (base s a c d tail) 174 i := by
  rw [row,shifted,stepBy,Recurrent.frame]
  exact East.sameSite (by decide) (by omega)

/-- The first difference from flipping +92 after both preceding cards. -/
theorem separation :
    let x := run (row s a c d tail) 6786
    x (↑(edge a c)-3139)=xor (a || !c) d ∧
    ∀i : Int,i<edge a c → x (i-3139)=run (row s a c false tail) 6786 (i-3139) := by
  have l : edge a c<3296 := by cases a <;> cases c <;> decide
  have z := (afterSecond s a c d tail 0).data
  constructor
  · dsimp only
    rw [physical]
    have v := z (edge a c) l
    rw [Int.zero_add] at v
    exact v.symm.trans (checked a c d).2.2.1
  intro i h
  rw [physical,physical]
  by_cases e : i<0
  · have u (b : Bool) := (afterSecond s a c b tail (-i).toNat).tape i
      (by rw [List.length_append];have := Supply.enough _ s.positive 0 (-i).toNat;omega) e
    exact (u d).trans (u false).symm
  have v := z.replace (Nat.le_of_lt l) (checked a c d).2.1 i.toNat (by omega)
  have r := (afterSecond s a c false tail 0).data i.toNat (by omega)
  rw [show (0:Int)+↑i.toNat=i by omega] at v r
  exact v.symm.trans r

theorem transfer (m : Nat) :
    Held (stepBy (base s a c d tail) 330) (Supply.tape s.script 0 m)
      20 (entry (mk d (xor a c))) ∧
    Window.Silent (Penta.Tern.frame (grid s a c d tail) 174) 0 156 := by
  have z := Window.sound (n:=156) (afterSecond s a c d tail m) length guarded (checked a c d).2.2.2
  rw [←stepBy_add,place] at z
  rw [frameAt]
  exact z

variable (p : Radix.Plan)

theorem ready (m : Nat) :
    Radix.Ready (Penta.Tern.frame (grid (Pair.source p) a c d tail) 330)
      (Supply.tape (Radix.script p) 1 m) (p 0) (mk d (xor a c)) := by
  rw [frameAt,←place]
  exact Radix.enter (c:=p 0) (transfer (Pair.source p) a c d tail (m+1)).1

theorem thirdCard :
    Displays (Penta.Tern.frame (grid (Pair.source p) a c d tail) 330) (p 0) d (xor a c) :=
  displays (ready a c d tail p 0)

theorem armed : Radix.Armed p 1 (Penta.Tern.frame (grid (Pair.source p) a c d tail) 384)
    (xor (xor a c) (d && (p 0).toggle)) := by
  have r : Radix.Stored p 1
      (stepBy (release (Penta.Tern.frame (grid (Pair.source p) a c d tail) 330)) 53)
      (xor (xor a c) (d && (p 0).toggle)) := by
    intro m
    have e := (Radix.runSlot (ready a c d tail p m)).1
    rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a)] at e
    exact e
  have t := r.arm
  rw [aligned,←compose] at t
  exact t

theorem parity (h : (p 0).toggle=true) :
    let x := row (Pair.source p) a c d tail
    run x 485 (-217)=a ∧ run x 4697 (-2161)=c ∧ run x 4697 (-2158)=a ∧
      run x 12887 (-5941)=d ∧ run x 12887 (-5938)=xor a c ∧
      run x 14993 (-6910)=xor (xor a c) d := by
  have f := (firstCard (Pair.source p) a c d tail).2.2.1
  have g := (secondCard (Pair.source p) a c d tail).2
  have k := thirdCard a c d tail p
  have t := (armed a c d tail p).pins.2
  rw [location] at f
  rw [Displays,location,location] at g k
  rw [location,h,Bool.and_true] at t
  exact ⟨f,g.1,g.2.1,k.1,k.2.1,t⟩

theorem returned (j m : Nat) :
    ∃u,Held (stepBy (base (Pair.source p) a c d tail) (330+54*j))
      (Supply.tape (Radix.script p) j m) 20 (entry u) := by
  induction j generalizing m with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨_,(transfer (Pair.source p) a c d tail m).1⟩
  | succ j ih =>
    obtain ⟨u,w⟩ := ih (m+1)
    have v := (Radix.runSlot (Radix.enter (c:=p j) (ys:=Supply.tape (Radix.script p) (j+1) m) w)).1
    rw [toRelease,←stepBy_add,←stepBy_add] at v
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨_,v⟩

theorem periodic (r : Nat) (hr : 0<r) (cycle : ∀j,p (j+r)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (row (Pair.source p) a c d tail) := by
  have same (j m : Nat) : Supply.tape (Radix.script p) (j+r) m=Supply.tape (Radix.script p) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+r+1=j+1+r by omega,ih]
      simp only [Radix.script,cycle]
  apply Rotor.Front.Pulse.half_period (39*(330+54*r)) (39*330) (57*(54*r))
    (-7-57*↑(330+54*r:Nat)) (by omega)
  intro i l
  let k := i+7+57*↑(330+54*r:Nat)
  have neg : k<0 := by unfold k;omega
  have atWest (j : Nat) :
      stepBy (base (Pair.source p) a c d tail) (330+54*j) k=Supply.west (Radix.script p) j k := by
    obtain ⟨_,w⟩ := returned a c d tail p j (-k).toNat
    exact w.tape k (by have z := Supply.enough _ (Radix.positive p) j (-k).toNat;omega) neg
  have z := atWest (0+r)
  have v := atWest 0
  rw [stepBy,Recurrent.frame,Supply.west,same 0] at z
  rw [stepBy,Recurrent.frame,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((z.trans v.symm).trans ?_)
  · exact East.sameSite (by omega) (by unfold k;omega)
  exact East.sameSite (by omega) (by unfold k;omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple
