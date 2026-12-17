import Rule30.BobbinStationArrayCopy

/-!
On erase with prior zero the 278 sites from -271 through 6 are fixed.
The next site west distinguishes an upcoming keep from an upcoming
invert. It is the leftmost bit of one fixed stationary detector.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Motion (Tape)
open Compact (Suffix)
open Packet (Has evolve)
open Plan.Packed (join)
set_option Elab.async false
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

def command (d : Bool) : Op := if d then .keep else .invert

def wanted (i : Int) :=
  if i= -272 then false
  else if i< -33 then (block .erase).testBit (i+271).toNat
  else (signal .erase false).testBit (i+33).toNat

def detector : Detector :=
  ⟨-272,List.ofFn (fun i : Fin 279 => wanted (-272+↑i.val)),by intro e;have a := congrArg List.length e;rw [List.length_ofFn,List.length_nil] at a;contradiction⟩

variable {x y : Row} {v : Tape} {p d : Bool}

theorem fires : detector.fires x ↔ ∀ i : Int, -272≤i → i≤6 → x i=wanted i := by
  constructor
  · intro h i lo hi
    have l : (i+272).toNat<279 := by omega
    have a := h ⟨(i+272).toNat,by simpa only [detector,List.length_ofFn]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn,
      show (-272:Int)+↑(i+272).toNat=i by omega] using a
  intro h i
  have a := i.isLt
  simp only [detector,List.length_ofFn] at a
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using
    h (-272+↑i.val) (by omega) (by omega)

theorem identical (e : ∀ i : Int, -272≤i → i≤6 → x i=y i) :
    detector.fires x ↔ detector.fires y := by
  rw [fires,fires]
  exact ⟨fun h i l u => (e _ l u).symm.trans (h _ l u),
    fun h i l u => (e _ l u).trans (h _ l u)⟩

theorem implies (h : detector.fires x) : Pair.detector.fires x := by
  rw [Pair.detector,triggered]
  intro i hi
  rw [fires.mp h _ (by omega) (by omega),wanted,if_neg (by omega),if_neg (by omega),
    show ((-33:Int)+↑i+33).toNat=i by omega]

theorem base (h : Input x (controller .erase v) false) :
    ∀ i : Int, -271≤i → i≤6 → x i=wanted i := by
  intro i lo hi
  rw [wanted,if_neg (by omega)]
  split
  · have a := h.block (i+271).toNat (by omega)
    rw [show (-271:Int)+↑(i+271).toNat=i by omega] at a
    exact a.symm
  have a := h.signal (i+33).toNat (by omega)
  rw [show (-33:Int)+↑(i+33).toNat=i by omega] at a
  exact a.symm

private theorem bit : ∀ b : Bool,
    (evolve (join 1 1 b.toNat (join 1 272 (block .erase) 0)) 272).testBit 0=(!b) := by
  decide +kernel

private theorem look (v : Tape) :
    controller .erase v 272=(!v 0) := by
  let y : Row := fun i => if i≤0 then controller .erase v (-i).toNat else false
  have h : Input y (controller .erase v) true := by
    apply make
    · intro i
      simp [y,show (0:Int)-↑i≤0 by omega]
    · rfl
    intro j lo hi
    simp [y,show ¬j≤0 by omega]
  have s : Suffix y 1 0 := by
    intro i
    simp [y,show ¬(1:Int)+↑i≤0 by omega]
  have a := Suffix.prepend (j:=-271) (n:=272) s h.block
  have b : Has y (-272) 1 (y (-272)).toNat := by
    intro i hi
    rw [show i=0 by omega]
    cases c : y (-272) <;> simp [c]
  have w := (Suffix.prepend (j:=-272) (n:=1) a b).after 272 0
  have f : run y 272 0=v 0 := h.round.left 0
  change (evolve _ 272).testBit 0=run y 272 0 at w
  rw [bit,f] at w
  exact Bool.not_inj (w.trans (Bool.not_not _).symm)

theorem prediction (h : Input x (controller .erase (controller (command d) v)) p) :
    x (-272)=(!d) := by
  have a : controller (command d) v 0=d := by
    have e := fixedBlock (command d) v 271 (by decide)
    change (block (command d)).testBit 271=controller (command d) v 0 at e
    rw [←e]
    cases d <;> decide +kernel
  exact (h.left 272).trans ((look _).trans (congrArg Bool.not a))

theorem test (h : Input x (controller .erase (controller (command d) v)) p) :
    detector.fires x ↔ p=false ∧ d=true := by
  constructor
  · intro t
    have a := implies t
    rw [Pair.detector,h.watch] at a
    have b := fires.mp t (-272) (by decide) (by decide)
    rw [prediction h] at b
    have e : (!d)=false := b
    exact ⟨a.2,by simpa using e⟩
  rintro ⟨rfl,rfl⟩
  apply fires.mpr
  intro i lo hi
  by_cases e : i= -272
  · rw [e,prediction h]; rfl
  exact base h _ (by omega) hi

end Rule30.Quad.Command.BobbinStation.Bank.Array
