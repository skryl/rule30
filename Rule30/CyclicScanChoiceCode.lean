import Rule30.CyclicScanChoiceInput

/-! Use the literal cyclic-tag input B a₀0 a₁0 ... for the
finite encoder. The first letter controls only the western preparation,
the remaining data occupy independently chosen scan records. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

abbrev links := CyclicScan.Canal.span
abbrev edge := CyclicScan.Canal.extent

def pairs (w : Word) : Input := w.map fun a => (a,false)
def seed (r : Nat) (b : Bool) (w : Word) := setup (pairs w) (links r w.length) b
def print (r : Nat) (v : Word) :=
  let p := encode v.tail
  setup p (links r p.length) (v.headD false)

def code (r : Nat) : Encoding where
  left := CyclicScan.Canal.left
  right := HiddenTile.Station.code.right
  start := fun _ => 42
  data := fun v => List.ofFn fun i : Fin (edge r (encode v.tail).length-42).toNat =>
    print r v (42+↑i.val)

theorem pairs.length (w : Word) : (pairs w).length=w.length := by simp [pairs]

theorem pairs.high (w : Word) : high (pairs w)=w.count true := by
  simp [CyclicScan.high,pairs,List.map_map,Function.comp_def]

theorem parse (b : Bool) (w : Word) : encode (input b w).tail=pairs w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a,false)::encode (input b w).tail=(a,false)::pairs w
    rw [ih]

theorem compatible (r : Nat) (b : Bool) (w : Word) :
    Bridge (run (seed r b w)) (Gate.stage w.length) (links r w.length) b := by
  have h := live (pairs w) r b
  rw [pairs.length] at h
  exact h

theorem printed (r : Nat) (v : Word) : (code r).row v=print r v := by
  funext i
  rw [Encoding.row]
  dsimp only [code,print]
  generalize encode v.tail=w
  generalize v.headD false=b
  split
  · rename_i l
    have p : Lower (setup w (links r w.length) b) 41 11 :=
      (live w r b).past 0 (by unfold Gate.stage;omega)
    simp only [Period.read,CyclicScan.Canal.left,List.get_eq_getElem,List.length_ofFn,
      List.getElem_ofFn]
    rw [CyclicScan.Canal.background,←p,show (41:Int)-↑(42-i-1).toNat=i by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (42:Int)+↑(i-42).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  have z : edge r w.length=portAt (links r w.length)+launch w.length+87 := rfl
  have a : 42≤edge r w.length := by
    rw [z];unfold portAt CyclicScan.Canal.contact CyclicScan.Canal.base launch;omega
  rw [setup,CyclicScan.Canal.load,
    if_neg (by unfold Gate.lip launch at *;omega),raw,
    if_neg (by omega),if_neg (by omega)]
  simp only [HiddenTile.Station.code,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  change (HiddenTile.tile false).testBit _=(HiddenTile.tile false).testBit
    ((i+147-portAt (links r w.length)-launch w.length)%26).toNat
  apply congrArg ((HiddenTile.tile false).testBit)
  omega

theorem encoded (r : Nat) (b : Bool) (w : Word) :
    (code r).row (input b w)=seed r b w := by
  rw [printed,print,parse,pairs.length];rfl

end Rule30.CyclicScan.Choice
