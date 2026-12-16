import Rule30.DrumPitchLogicIntakeTriple
import Rule30.DrumPitchLogicIntakeWrite

/-! Decode three initial cells into a two-bit register. The first
two receipts use the same physical cards as Triple. Any certified
quiet route from their wake to a standard entry packet can then
feed an unlimited number of two-bit updates. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
open DrumMirror.Rail (Held shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

structure Fold where
  blocks : Nat
  route : List Nat
  result : Bool → Bool → Bool → Data
  length : route.length=3*blocks
  guarded : route.all safe=true
  checked : ∀a c d,Window.check (result a c d) 0 route (Triple.deep a c d)=true

namespace Fold
variable (f : Fold) (s : Pair.Source) (a c d : Bool) (tail : Row)

def program := Pair.start++Triple.middle++f.route
def width := 3674+21*f.blocks
def stop := 174+f.blocks

def base : Row := fun i =>
  if i<0 then East.west s.script f.program i else
    if i<f.width then (Triple.seed a c d).testBit i.toNat else tail (i-7)

def row := DrumMirror.Rail.shift (f.base s a c d tail) (-7)
def grid := run (f.row s a c d tail) 17

theorem frameAt : f.grid s a c d tail=film (f.base s a c d tail) := by
  funext i;rw [grid,row,shifted,film,DrumMirror.Rail.shift]

theorem location (k : Nat) (i : Int) : Penta.Tern.frame (f.grid s a c d tail) k i=
    run (f.row s a c d tail) (17+39*k) (i-18*(k:Int)) := by
  rw [Penta.Tern.frame,grid,←run_add]

theorem inputs :
    f.row s a c d tail 15=a ∧ f.row s a c d tail 54=c ∧ f.row s a c d tail 92=d := by
  have h : 100≤f.width := by unfold width;omega
  simp only [row,DrumMirror.Rail.shift,base]
  rw [if_neg (by decide),if_pos (by omega),if_neg (by decide),if_pos (by omega),
    if_neg (by decide),if_pos (by omega)]
  exact (Triple.initial a c d).2

theorem only (u v w : Bool) (i : Int) (h : i≠15) (l : i≠54) (t : i≠92) :
    f.row s a c d tail i=f.row s u v w tail i := by
  simp only [row,DrumMirror.Rail.shift,base]
  split
  · rfl
  split
  · have r : (i- -7).toNat≠22 := by omega
    have z : (i- -7).toNat≠61 := by omega
    have k : (i- -7).toNat≠99 := by omega
    simp only [Triple.seed,Pair.seed,Nat.testBit_xor,Pair.Source.unchanged r,
      Pair.Source.unchanged z,Pair.Source.unchanged k]
  rfl

theorem put :
    EdgeTrain.put (EdgeTrain.put (EdgeTrain.put (f.row s false false false tail) 15 a) 54 c) 92 d=
      f.row s a c d tail := by
  funext i
  by_cases t : i=92
  · subst i;exact (f.inputs s a c d tail).2.2.symm
  rw [EdgeTrain.put,if_neg t]
  by_cases l : i=54
  · subst i;exact (f.inputs s a c d tail).2.1.symm
  rw [EdgeTrain.put,if_neg l]
  by_cases h : i=15
  · subst i;exact (f.inputs s a c d tail).1.symm
  rw [EdgeTrain.put,if_neg h]
  exact f.only s false false false tail a c d i h l t

theorem exterior (i : Int) (h : (f.width:Int)-7≤i) : f.row s a c d tail i=tail i := by
  have : 100≤f.width := by unfold width;omega
  rw [row,DrumMirror.Rail.shift,base,if_neg (by omega),if_neg (by omega),show i- -7-7=i by omega]

theorem prepared (m : Nat) :
    Held (f.base s a c d tail)
      (Pair.start++(Triple.middle++(f.route++Supply.tape s.script 0 m)))
      f.width (Triple.seed a c d) := by
  rw [←List.append_assoc,←List.append_assoc]
  constructor
  · intro i l h
    rw [base,if_pos h]
    exact East.prepared _ s.positive f.program m i l h
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem firstCard : run (f.row s a c d tail) 13 9=a ∧ Dark (f.grid s a c d tail) ∧
    Triple.Displays (Penta.Tern.frame (f.grid s a c d tail) 12) Pair.card a false := by
  have z := f.prepared s a c d tail 0
  rw [Pair.start,List.append_assoc] at z
  obtain ⟨v,r,t⟩ := selected (x:=f.base s a c d tail) (a:=a) (b:=false)
    (ys:=Radix.slot Pair.card++(Triple.middle++(f.route++Supply.tape s.script 0 0)))
    ⟨z.tape,z.data.replace (by unfold width;omega) (Triple.initial a c d).1⟩
  rw [frameAt,←place,row,shifted]
  exact ⟨v,t,Triple.displays (Radix.enter (c:=Pair.card) r)⟩

theorem afterFirst (m : Nat) :
    Held (stepBy (f.base s a c d tail) 66) (Triple.middle++(f.route++Supply.tape s.script 0 m))
      (2288+21*f.blocks) (Triple.wake a c d) := by
  have t := Window.march (f.prepared s a c d tail m) Pair.protectedStart
    (by rw [Pair.lengths.1,width];omega)
  rw [Pair.lengths.1,show f.width-7*198=2288+21*f.blocks by unfold width;omega] at t
  exact t

theorem secondCard : Window.Silent (Penta.Tern.frame (f.grid s a c d tail) 66) 0 54 ∧
    Triple.Displays (Penta.Tern.frame (f.grid s a c d tail) 120) Pair.card c a := by
  have h := f.afterFirst s a c d tail 0
  rw [Triple.middle,List.append_assoc] at h
  have z := Window.sound (n:=54) (x:=stepBy (f.base s a c d tail) 66)
    (ys:=Radix.slot Pair.card++(f.route++Supply.tape s.script 0 0))
    ⟨h.tape,fun i l => h.data i (by omega)⟩
    Pair.lengths.2 Pair.protectedRoute (Triple.checked a c d).1
  rw [←stepBy_add,place] at z
  rw [frameAt,←place _ 120]
  exact ⟨z.2,Triple.displays (Radix.enter (c:=Pair.card) z.1)⟩

theorem afterSecond (m : Nat) :
    Held (stepBy (f.base s a c d tail) 174) (f.route++Supply.tape s.script 0 m)
      (20+21*f.blocks) (Triple.deep a c d) := by
  have t := Window.march (f.afterFirst s a c d tail m) Triple.protectedMiddle
    (by rw [Triple.size];omega)
  rw [Triple.size,stepBy,←Recurrent.frame_add,
    show 2288+21*f.blocks-7*324=20+21*f.blocks by omega] at t
  exact t

theorem transfer (m : Nat) :
    Held (stepBy (f.base s a c d tail) f.stop) (Supply.tape s.script 0 m)
      20 (entry (f.result a c d)) ∧
    Window.Silent (Penta.Tern.frame (f.grid s a c d tail) 174) 0 f.blocks := by
  have z := Window.sound (f.afterSecond s a c d tail m) f.length f.guarded (f.checked a c d)
  rw [←stepBy_add,place] at z
  rw [frameAt]
  exact z

variable (p : Program) {R : Nat} (h : 2≤R)

theorem stored (j : Nat) :
    Stored p R j (stepBy (f.base (Pair.Write.source p h) a c d tail) (f.stop+20*R*j))
      (state p (f.result a c d) j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,state]
    exact fun m => (f.transfer (Pair.Write.source p h) a c d tail m).1
  | succ j ih =>
    have z := ih.enter.1.store h
    rw [toRelease,←stepBy_add,show 1+(20*R-1)=20*R by omega,←stepBy_add] at z
    rw [state,Nat.mul_succ,←Nat.add_assoc]
    exact z

theorem observe (j : Nat) :
    let y := Penta.Tern.frame (f.grid (Pair.Write.source p h) a c d tail) (f.stop+20*R*j)
    let u := state p (f.result a c d) j
    y (-1)=front u ∧ y 2=rear u ∧ y 4=status u ∧ Signals y R u ∧ Fresh p R j y u := by
  have z := (f.stored a c d tail p h j).enter
  rw [place,←frameAt] at z
  obtain ⟨v,w⟩ := Door.pins (z.1 0)
  exact ⟨v,w,z.2,(runSlot h (z.1 0)).2,z.1⟩

theorem periodic (start r : Nat) (hr : 0<r) (cycle : ∀j,start≤j → p (j+r)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (f.row (Pair.Write.source p h) a c d tail) := by
  have same (j m : Nat) (l : start≤j) :
      Supply.tape (Logic.script p R) (j+r) m=Supply.tape (Logic.script p R) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+r+1=j+1+r by omega,ih _ (by omega)]
      simp only [Logic.script,cycle j l]
  have pos : 0<20*R*r := Nat.mul_pos (by omega) hr
  have eq := Nat.mul_add (20*R) start r
  apply Rotor.Front.Pulse.half_period (39*(f.stop+20*R*(start+r))) (39*(f.stop+20*R*start))
    (57*(20*R*r)) (-7-57*↑(f.stop+20*R*(start+r):Nat)) (by omega)
  intro i l
  let k := i+7+57*↑(f.stop+20*R*(start+r):Nat)
  have neg : k<0 := by unfold k;omega
  have z := (f.stored a c d tail p h (start+r)).left h k neg
  have v := (f.stored a c d tail p h start).left h k neg
  rw [stepBy,Recurrent.frame,Logic.west,Supply.west,same start _ (Nat.le_refl _)] at z
  rw [stepBy,Recurrent.frame,Logic.west,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((z.trans v.symm).trans ?_)
  · exact East.sameSite (by omega) (by unfold k;omega)
  exact East.sameSite (by omega) (by unfold k;omega)

end Fold
end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake
