import Rule30.CopperDamaskMasks

/-! The live marker and its operand are raw cells before any earlier marker. The completed broadcast goes to an all-time site-2 detector, including on the edited trajectory. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

variable {α : Type} (k : Kit α)

def encoding (f : List Bool → List α) :=
  code (fun w => padded 0 (script k (f w))) (fun _ => .first)

theorem periodic (f : List Bool → List α) (w : List Bool) :
    (encoding k f).row w=row k (f w) := by rw [encoding,encoded];rfl

def setup (u : List α) (x : α) := [delta true]++walk k u++[delta (k.flag x)]

theorem ready (u : List α) (x : α) (h : choice k false u=false) :
    (setup k u x).foldl applyTo .first=pin (acc k.flag u ^^ k.flag x) := by
  rw [setup,List.foldl_append,List.foldl_append,show List.foldl applyTo State.first [delta true]=
    pin false by rfl,capture,h,if_neg (by decide),List.foldl_cons,List.foldl_nil,
    applyTo,Twill.moves,Bool.false_xor]

theorem setupSize (u : List α) (x : α) : (setup k u x).length=4*u.length+2 := by
  rw [setup,List.length_append,List.length_append,walkSize,List.length_singleton,
    List.length_singleton];omega

def back (w : List α) (x : α) (v : List α) :=
  Twill.restore (k.request x)::trap (k.request x)::(walk k v++[latch]++put k w (ports w.length k.n))

theorem readyScript (u : List α) (x : α) (v : List α) :
    let w := u++x::v
    script k w=setup k u x++display (k.request x)::back k w x v := by
  dsimp only
  simp only [script,setup,head,walk,List.flatMap_append,List.flatMap_cons,probe,gate,back,
    List.append_assoc,List.cons_append,List.nil_append]

theorem marker (u : List α) (x : α) (v : List α) (h : choice k false u=false) :
    let w := u++x::v
    let j := 4*u.length+2
    let q := acc k.flag u ^^ k.flag x
    run (row k w) (tick j) (place (width k w.length) j+4)=q ∧
    cell (run (row k w)) (width k w.length) j=k.request x q := by
  let w := u++x::v
  have r := ready k u x h
  have a := (Skein.indicators (setup k u x) (display (k.request x)::back k w x v)).1
  have b := Twill.showCell (setup k u x) (back k w x v) (k.request x) _ r
  dsimp only at b
  rw [←readyScript,size,setupSize,r] at a
  rw [←readyScript,size,setupSize] at b
  refine ⟨?_,b⟩
  dsimp only [row]
  rw [a]
  cases acc k.flag u <;> cases k.flag x <;> decide

def informs (n : Nat) (r : Nat → Row) (b : Bool) :=
  (Skein.report r ↔ b=true) ∧ (b=true → Skein.first r (date (width k n)+15)) ∧
  (b=false → ¬Skein.report r)

theorem testResult {n : Nat} {r : Nat → Row} (b : Bool)
    (h : (pin b=.first → Skein.first r (date (width k n)+15)) ∧
      (pin b≠.first → ¬Skein.report r)) : informs k n r b := by
  cases b
  · have q := h.2 (by decide)
    exact ⟨iff_of_false q (by decide),fun g => by contradiction,fun _ => q⟩
  have q := h.1 rfl
  exact ⟨iff_of_true ⟨_,q.1⟩ rfl,fun _ => q,fun g => by contradiction⟩

theorem alarm (w : List α) : informs k w.length (run (row k w)) (choice k false w) := by
  have z := Weft.vertical (script k w) .first
  rw [size,script,List.foldl_append,neutral,result] at z
  exact testResult k _ z

theorem editedAlarm (w : List α) (nw : w≠[]) (m : 0<k.n) :
    informs k w.length (path k w true) (!choice k false w) := by
  have t : put k w (ports w.length k.n)≠[] := by
    have e := present (b:=false) (i:=0) (j:=0) (List.length_pos_iff.mpr nw) m
    have l : 0<(ports w.length k.n).length := List.length_pos_iff.mpr (List.ne_nil_of_mem e)
    rw [←List.length_pos_iff,putSize];exact Nat.mul_pos (by unfold stride;omega) l
  obtain ⟨f,v,d⟩ := List.exists_cons_of_ne_nil t
  have z := Skein.arm (head k w) (by rw [headSize];omega) f v _ (result k w)
  dsimp only [Skein.demo] at z
  rw [←d,neutral,←script,size,headSize] at z
  rw [path,running,if_pos rfl,Twill.marked,size]
  exact testResult k _ z

end Rule30.Copper.Damask
