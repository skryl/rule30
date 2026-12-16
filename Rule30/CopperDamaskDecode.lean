import Rule30.CopperDamaskTable

/-! Each letter ID has two lanes. Only the physically selected branch can contain a high. The first word and its successor are both read from that same trajectory. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

def light (n : Nat) (r : Nat → Row) (s : Bool) (i j : Nat) (y : α) :=
  let z := offset a c s (a.n*j+a.id y)
  lamp (kit a c) n r false i z || lamp (kit a c) n r true i z

def state (w : List α) (e : Bool) := choice (kit a c) false w ^^ e
def trace (w : List α) (e : Bool) := path (kit a c) w e

theorem lit (u : List α) (x : α) (v : List α) (e s : Bool)
    {j : Nat} (h : j<room a c) (y : α) :
    let w := u++x::v
    light a c w.length (trace a c w e) s u.length j y=true ↔
      (payload c x (acc c.flag u ^^ c.flag x) (state a c w e) s)[j]?=some y := by
  have g := inside a c (gateBit a c h y) s
  dsimp only [light,trace,state]
  rw [emitted _ u x v e false g,emitted _ u x v e true g]
  cases choice (kit a c) false (u++x::v) ^^ e
  · simpa [kit] using indicated a c x (acc c.flag u ^^ c.flag x) false s h y
  simpa [kit] using indicated a c x (acc c.flag u ^^ c.flag x) true s h y

def read (n : Nat) (r : Nat → Row) (s : Bool) (i j : Nat) :=
  a.all.find? (light a c n r s i j)

theorem identified (u : List α) (x : α) (v : List α) (e s : Bool)
    {j : Nat} (h : j<room a c) :
    let w := u++x::v
    read a c w.length (trace a c w e) s u.length j=
      (payload c x (acc c.flag u ^^ c.flag x) (state a c w e) s)[j]? := by
  dsimp only [read]
  cases b : a.all.find? _ with
  | some y => exact ((lit a c u x v e s h y).mp (List.find?_some b)).symm
  | none =>
    symm
    cases g : (payload c x _ _ s)[j]? with
    | none => rfl
    | some y =>
      exact False.elim (List.find?_eq_none.mp b y (a.complete y) ((lit a c u x v e s h y).mpr g))

def readSlot (n : Nat) (r : Nat → Row) (s : Bool) (i : Nat) :=
  Twill.collect (room a c) (read a c n r s i)
def extract (n : Nat) (r : Nat → Row) (s : Bool) :=
  (Twill.collect n (fun i => some (readSlot a c n r s i))).flatten

theorem complete (u : List α) (x : α) (v : List α) (e s : Bool) :
    let w := u++x::v
    (strips c (state a c w e) s false w)[u.length]?=
      some (readSlot a c w.length (trace a c w e) s u.length) := by
  dsimp only
  rw [selected,Bool.false_xor]
  symm
  exact congrArg some (Twill.collectSpec _ _ _ (limit a c _ _ _ _)
    (fun i h => identified a c u x v e s h))

theorem outputs (w : List α) (e s : Bool) :
    extract a c w.length (trace a c w e) s=
      if s then (Track.sweep c false w).flatMap (c.output (state a c w e))
      else Track.sweep c false w := by
  rw [←compose,extract]
  apply congrArg List.flatten
  apply Twill.collectSpec
  · rw [sizeStrips];exact Nat.le_refl _
  intro i h
  have g := complete a c (w.take i) w[i] (w.drop (i+1)) e s
  dsimp only at g
  rw [List.getElem_cons_drop_succ_eq_drop,List.take_append_drop,
    List.length_take,Nat.min_eq_left (by omega)] at g
  exact g.symm

end Rule30.Copper.Damask
