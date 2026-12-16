import Rule30.DrumPitchLogicIntakePairTable
import Rule30.DrumPitchLogicEast

/-! Two independent eastern inputs are consumed on the same ordinary
orbit. Between the two live cards, every pin and every sampled data
and report lamp is dark. The second card starts with the new bit and
the first card's computed phase, and retains all later commands. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair
open DrumMirror.Rail (Held shifted)
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

def program := start++route

/-- The common prefix works before any positive-length stream of
western commands. It can feed a nine-way card or a two-bit update. -/
structure Source where
  supply ::
  script : Supply.Script
  positive : ∀j,0<(script j).length

namespace Source
variable (s : Source) (a c : Bool) (tail : Row)

def base : Row := fun i =>
  if i<0 then East.west s.script program i else
    if i<2540 then (seed a c).testBit i.toNat else tail (i-7)

def row := DrumMirror.Rail.shift (base s a c tail) (-7)
def grid := run (row s a c tail) 17

theorem frameAt : grid s a c tail=film (base s a c tail) := by
  funext i;rw [grid,row,shifted,film,DrumMirror.Rail.shift]

theorem inputs : row s a c tail 15=a ∧ row s a c tail 54=c := (firstInput a c).2

theorem unchanged {i k : Nat} (h : i≠k) (b : Bool) : (mask k b).testBit i=false := by
  cases b with
  | false => exact Nat.zero_testBit _
  | true =>
    change (1 <<< k).testBit i=false
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [h,Ne.symm h]

theorem only (u v : Bool) (i : Int) (h : i≠15) (l : i≠54) :
    row s a c tail i=row s u v tail i := by
  simp only [row,DrumMirror.Rail.shift,base]
  split
  · rfl
  split
  · have r : (i- -7).toNat≠22 := by omega
    have s : (i- -7).toNat≠61 := by omega
    simp only [seed,Nat.testBit_xor,unchanged r,unchanged s]
  rfl

theorem exterior (i : Int) (h : 2533≤i) : row s a c tail i=tail i := by
  rw [row,DrumMirror.Rail.shift,base,if_neg (by omega),if_neg (by omega),show i- -7-7=i by omega]

theorem prepared (m : Nat) :
    Held (base s a c tail) (start++(route++Supply.tape s.script 0 m)) 2540 (seed a c) := by
  rw [←List.append_assoc]
  constructor
  · intro i l h
    rw [base,if_pos h]
    exact East.prepared _ (s.positive) program m i l h
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem firstCard :
    let x := grid s a c tail
    let y := Penta.Tern.frame x 12
    run (row s a c tail) 13 9=a ∧ Dark x ∧ y (-1)=a ∧ y 2=false ∧
      (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
      ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output card (mk a false) k ∧
        Penta.Tern.lamp y (6*k+3)=Radix.flag card (mk a false) k := by
  have z := prepared s a c tail 0
  rw [start,List.append_assoc] at z
  obtain ⟨v,r,t⟩ := selected (x:=base s a c tail) (a:=a) (b:=false)
    (ys:=Radix.slot card++(route++Supply.tape s.script 0 0))
    ⟨z.tape,z.data.replace (by decide) (firstInput a c).1⟩
  have g := Radix.enter (c:=card) r
  have e := Door.pins g
  rw [(by decide : ∀a b,front (mk a b)=a),(by decide : ∀a b,rear (mk a b)=b)] at e
  dsimp only
  rw [frameAt,←place,row,shifted]
  exact ⟨v,t,e.1,e.2,(Radix.runSlot g).2⟩

theorem afterCard (m : Nat) :
    Held (stepBy (base s a c tail) 66) (route++Supply.tape s.script 0 m)
      1154 (wake a c) := by
  have t := Window.march (prepared s a c tail m) protectedStart (by rw [lengths.1];decide)
  rw [lengths.1] at t
  exact t

theorem transfer (m : Nat) :
    Held (stepBy (base s a c tail) 120) (Supply.tape s.script 0 m)
      20 (entry (mk c a)) ∧ Window.Silent (Penta.Tern.frame (grid s a c tail) 66) 0 54 := by
  have z := Window.sound (n:=54) (afterCard s a c tail m) lengths.2 protectedRoute (decode a c)
  rw [←stepBy_add,place] at z
  rw [frameAt]
  exact z

theorem location (k : Nat) (i : Int) : Penta.Tern.frame (grid s a c tail) k i=
    run (row s a c tail) (17+39*k) (i-18*(k:Int)) := by
  rw [Penta.Tern.frame,grid,←run_add]

theorem repeating (r start d : Nat) (hr : 0<r) (hd : 0<d)
    (cycle : ∀j,start≤j → s.script (j+d)=s.script j)
    (left : ∀j,start≤j → ∀i,i<0 → stepBy (base s a c tail) (120+r*j) i=Supply.west s.script j i) :
    Rotor.Front.Pulse.eventuallyRepeats (row s a c tail) := by
  have same (j m : Nat) (l : start≤j) : Supply.tape s.script (j+d) m=Supply.tape s.script j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+d+1=j+1+d by omega,ih _ (by omega),cycle j l]
  have pos : 0<r*d := Nat.mul_pos hr hd
  have eq := Nat.mul_add r start d
  apply Rotor.Front.Pulse.half_period (39*(120+r*(start+d))) (39*(120+r*start)) (57*(r*d))
    (-7-57*↑(120+r*(start+d):Nat)) (by omega)
  intro i l
  let k := i+7+57*↑(120+r*(start+d):Nat)
  have neg : k<0 := by unfold k;omega
  have z := left (start+d) (by omega) k neg
  have v := left start (Nat.le_refl _) k neg
  rw [stepBy,Recurrent.frame,Supply.west,same start _ (Nat.le_refl _)] at z
  rw [stepBy,Recurrent.frame,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((z.trans v.symm).trans ?_)
  · exact East.sameSite (by omega) (by unfold k;omega)
  exact East.sameSite (by omega) (by unfold k;omega)

end Source

variable (p : Radix.Plan) (a c : Bool) (tail : Row)

def source : Source := ⟨Radix.script p,Radix.positive p⟩
def base := (source p).base a c tail
def row := (source p).row a c tail
def grid := (source p).grid a c tail

theorem frameAt : grid p a c tail=film (base p a c tail) :=
  (source p).frameAt a c tail

theorem inputs : row p a c tail 15=a ∧ row p a c tail 54=c := (source p).inputs a c tail

theorem only (u v : Bool) (i : Int) (h : i≠15) (l : i≠54) :
    row p a c tail i=row p u v tail i :=
  (source p).only a c tail u v i h l

theorem exterior (i : Int) (h : 2533≤i) : row p a c tail i=tail i :=
  (source p).exterior a c tail i h

theorem prepared (m : Nat) :
    Held (base p a c tail) (start++(route++Supply.tape (Radix.script p) 0 m)) 2540 (seed a c) :=
  (source p).prepared a c tail m

theorem firstCard :
    let x := grid p a c tail
    let y := Penta.Tern.frame x 12
    run (row p a c tail) 13 9=a ∧ Dark x ∧ y (-1)=a ∧ y 2=false ∧
      (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
      ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output card (mk a false) k ∧
        Penta.Tern.lamp y (6*k+3)=Radix.flag card (mk a false) k :=
  (source p).firstCard a c tail

theorem afterCard (m : Nat) :
    Held (stepBy (base p a c tail) 66) (route++Supply.tape (Radix.script p) 0 m)
      1154 (wake a c) :=
  (source p).afterCard a c tail m

theorem transfer (m : Nat) :
    Held (stepBy (base p a c tail) 120) (Supply.tape (Radix.script p) 0 m)
      20 (entry (mk c a)) ∧ Window.Silent (Penta.Tern.frame (grid p a c tail) 66) 0 54 :=
  (source p).transfer a c tail m

theorem location (k : Nat) (i : Int) : Penta.Tern.frame (grid p a c tail) k i=
    run (row p a c tail) (17+39*k) (i-18*(k:Int)) :=
  (source p).location a c tail k i

theorem physical (i : Int) : run (row p a c tail) 2574 (i-1195)=stepBy (base p a c tail) 66 i := by
  rw [row,Source.row,shifted,stepBy,Recurrent.frame]
  exact East.sameSite (by decide) (by omega)

/-- The effect of the second bit is still at least 538 cells east
of the command boundary after the first complete 54-block card. -/
theorem separation :
    let x := run (row p a c tail) 2574
    x (↑(edge a)-1195)=xor (!a) c ∧
    ∀i : Int,i<edge a → x (i-1195)=run (row p a false tail) 2574 (i-1195) := by
  have l : edge a<1154 := by cases a <;> decide
  have z := (afterCard p a c tail 0).data
  constructor
  · dsimp only
    rw [physical]
    have v := z (edge a) l
    rw [Int.zero_add] at v
    exact v.symm.trans (hidden a c).2
  intro i h
  rw [physical,physical]
  by_cases e : i<0
  · have d (b : Bool) := (afterCard p a b tail (-i).toNat).tape i
      (by rw [List.length_append];have := Supply.enough _ (Radix.positive p) 0 (-i).toNat;omega) e
    exact (d c).trans (d false).symm
  have v := z.replace (Nat.le_of_lt l) (hidden a c).1 i.toNat (by omega)
  have r := (afterCard p a false tail 0).data i.toNat (by omega)
  rw [show (0:Int)+↑i.toNat=i by omega] at v r
  exact v.symm.trans r

theorem ready (m : Nat) :
    Radix.Ready (Penta.Tern.frame (grid p a c tail) 120) (Supply.tape (Radix.script p) 1 m)
      (p 0) (mk c a) := by
  rw [frameAt,←place]
  exact Radix.enter (c:=p 0) (transfer p a c tail (m+1)).1

theorem secondCard :
    let y := Penta.Tern.frame (grid p a c tail) 120
    y (-1)=c ∧ y 2=a ∧ (∀i,0<i → i<54 → Penta.Tern.pin y i=false) ∧
      ∀k,k<9 → Penta.Tern.lamp y (6*k+2)=Radix.output (p 0) (mk c a) k ∧
        Penta.Tern.lamp y (6*k+3)=Radix.flag (p 0) (mk c a) k := by
  have h := ready p a c tail 0
  have e := Door.pins h
  rw [(by decide : ∀a b,front (mk a b)=a),(by decide : ∀a b,rear (mk a b)=b)] at e
  exact ⟨e.1,e.2,(Radix.runSlot h).2⟩

theorem armed : Radix.Armed p 1 (Penta.Tern.frame (grid p a c tail) 174)
    (xor a (c && (p 0).toggle)) := by
  have r : Radix.Stored p 1 (stepBy (release (Penta.Tern.frame (grid p a c tail) 120)) 53)
      (xor a (c && (p 0).toggle)) := by
    intro m
    have e := (Radix.runSlot (ready p a c tail m)).1
    rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a)] at e
    exact e
  have t := r.arm
  rw [aligned,←compose] at t
  exact t

/-- The two inputs meet in the computed phase of the next card.
All four assignments use one and the same control. -/
theorem parity (h : (p 0).toggle=true) :
    let x := row p a c tail
    run x 485 (-217)=a ∧ run x 4697 (-2161)=c ∧ run x 4697 (-2158)=a ∧
      run x 6803 (-3130)=xor a c := by
  have f := (firstCard p a c tail).2.2.1
  have g := secondCard p a c tail
  have t := (armed p a c tail).pins.2
  dsimp only at f g
  rw [location] at f
  rw [location,location] at g
  rw [location,h,Bool.and_true] at t
  exact ⟨f,g.1,g.2.1,t⟩

theorem later (j : Nat) (l : 0<j) :
    Radix.Stored p j (stepBy (base p a c tail) (120+54*j)) (xor a (c && (p 0).toggle)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j
      intro m
      have t := (Radix.runSlot (ready p a c tail m)).1
      rw [Radix.result,(by decide : ∀a b,rear (mk a b)=b),(by decide : ∀a b,front (mk a b)=a),
        frameAt,←place,toRelease,←stepBy_add,←stepBy_add] at t
      exact t
    have a := (ih (by omega)).arm
    have v := a.store false
    rw [a.idle,toRelease,←stepBy_add,←stepBy_add,Bool.false_and,Bool.xor_false] at v
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact v

theorem periodic (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a c tail) := by
  apply (source p).repeating a c tail 54 1 d (by decide) hd
  · intro j _;simp only [source,Radix.script,cycle]
  intro j l i hi
  exact (later p a c tail j l (-i).toNat).tape i
    (by have z := Supply.enough _ (Radix.positive p) j (-i).toNat;omega) hi

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair
