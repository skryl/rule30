import Rule30.DoubleRelayFrameBoard

/-!
The opening head lies immediately west of the rightmost one.
Canonicalization drops redundant high zeros while retaining one
upper slot for the two smallest inputs. The empty word denotes zero.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding low
open Fixed (Bits gate)
open Wire (origin horizon)
open Blocks (Program Report)

def upper (w : Bits) := normalized (Fixed.high w)
def seed (w : Bits) := data (upper w) (gate w)
def bound (w : Bits) := size (upper w).length

theorem prepare (w : Bits) :
    ∃ b bs, upper w=b::bs ∧ (bs=[] ∨ Peak bs) ∧ value w=value (gate w::b::bs) := by
  obtain ⟨b,bs,e,p⟩ := present (Fixed.high w)
  obtain ⟨c,cs,a,t⟩ := Blocks.prepare w
  refine ⟨b,bs,e,p,?_⟩
  rw [t,←a,←e,value,value,normal]

theorem prepared (bs : Bits) (q : Bool) : Armed (data bs q) origin := by
  have h := (supply bs q).openKey.1
  rw [exactSize] at h
  exact Window.armed h

theorem east (bs : Bits) (q : Bool) :
    Wire.East (data bs q) (Wire.site (width bs.length) (width bs.length)+1) := by
  have r := (supply bs q).east
  rwa [exactSize,Wire.right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r

def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := origin
  data w := List.ofFn fun i : Fin (bound w) => seed w (origin+↑i.val)

theorem row (w : Bits) : encoder.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [seed,(prepared _ _).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rule30.Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin+↑(i-origin).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,bound] at h
  rw [seed,(east _ _).far _ (by have := (cost (upper w).length).1;have : origin=9 := rfl;omega)]
  simp [Period.read]

theorem binary (w : Bits) :
    let n := (upper w).length
    let m := width n
    let x := encoder.row w
    let t := time n
    let r := tm (value w)
    let s := Wire.site m m
    Wire.East x (s+1) ∧
    Fixed.sim.Rel (begin 0 (value w)) x ∧
    (∃ rs : List Report, Observed x s (count n) rs ∧
      Program (begin 0 (value w)) rs (final r)) ∧
    (Halts (Two.step table) (stopped table) (begin 0 (value w)) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ r=true) ∧ Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  obtain ⟨b,bs,u,p,v⟩ := prepare w
  dsimp only
  rw [row,seed,u,v]
  have h := supply (b::bs) (gate w)
  have z := source p h
  obtain ⟨e,l⟩ := verdict b (gate w) p
  exact ⟨east _ _,z,clocked p h,Fixed.sim.correct z,e.ever.trans e.hears.symm,e.hears,e,l⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
