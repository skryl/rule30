import Rule30.DoubleRelayBlocksBoard

/-!
The same phase at column two for every word. A finite observer
uses the live header and group samples to follow the instructions.
The detector itself only needs the column.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding low
open Fixed (Bits gate)
open Wire (origin horizon)

def data (bs : Bits) (q : Bool) := Wire.board (width bs.length) (deck bs) q
def size (w : Nat) := (Wire.site (width w) (width w)-7).toNat
def time (w : Nat) := Window.date (horizon (width w))
def seed (w : Bits) := data (Fixed.high w) (gate w)
def bound (w : Bits) := size (Fixed.high w).length

theorem supply (bs : Bits) (q : Bool) :
    Wire.At (width bs.length) (data bs q) (deck bs) q := Wire.loaded (length bs)

theorem prepared (bs : Bits) (q : Bool) : Armed (data bs q) origin := by
  have h := (supply bs q).openKey.1
  rw [length] at h;exact Window.armed h

theorem cost (w : Nat) :
    ↑(size w)=Wire.site (width w) (width w)-7 ∧
    3*size w≤365*width w+456 ∧ 3*time w≤715*width w+939 := by
  have u : horizon (width w)=13*width w := rfl
  have r := Window.bounds (horizon (width w))
  have p := Window.pinLarge (horizon (width w))
  unfold size time Wire.site Window.center;omega

theorem edge (bs : Bits) (q : Bool) : Wire.East (data bs q) (8+↑(size bs.length)) := by
  have r := (supply bs q).east
  rw [length,Wire.right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r
  rw [show 8+↑(size bs.length)=Wire.site (width bs.length) (width bs.length)+1 by
    have := (cost bs.length).1;omega]
  exact r

theorem verdict (bs : Bits) (q : Bool) :
    Window.Report (data bs q) (tm (value (q::bs))) (time bs.length) ∧
    Window.Rhythm (data bs q) (tm (value (q::bs))) 0 (time bs.length+1) := by
  have e := (supply bs q).report
  have d := (supply bs q).beat
  rw [outcome,length,commute _ q,←Fixed.addBit] at e d
  rw [horizon,Nat.sub_self] at d
  exact ⟨e,d⟩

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
  rw [seed,(edge _ _).far _ (by have : origin=9 := rfl;omega)]
  simp [Period.read]

theorem prepare (w : Bits) :
    ∃ b bs, Fixed.high w=b::bs ∧ value w=value (gate w::b::bs) := by
  cases w with
  | nil => exact ⟨false,[],rfl,rfl⟩
  | cons q w => cases w with
    | nil => exact ⟨false,[],rfl,rfl⟩
    | cons b bs => exact ⟨b,bs,rfl,rfl⟩

theorem binary (w : Bits) :
    let n := (Fixed.high w).length
    let m := width n
    let x := encoder.row w
    let t := time n
    let r := tm (value w)
    Fixed.sim.Rel (begin 0 (value w)) x ∧
    Program (begin 0 (value w)) (observe x (Wire.site m m) n) (final r) ∧
    (Halts (Two.step table) (stopped table) (begin 0 (value w)) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ r=true) ∧
    Window.Report x r t ∧ Window.Rhythm x r 0 (t+1) := by
  obtain ⟨b,bs,u,v⟩ := prepare w
  dsimp only
  rw [row,seed,u,v]
  have h := supply (b::bs) (gate w)
  obtain ⟨e,l⟩ := verdict (b::bs) (gate w)
  exact ⟨source h,heard h,Fixed.sim.correct (source h),e.ever.trans e.hears.symm,e.hears,e,l⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
