import Rule30.TrackChimeFrostPinRow

/-! At tick zero no digit-dependent pulse has yet reached a
data filter. Its choice bit can therefore be supplied by the
nearby binary pin on the first transition. -/
namespace Rule30.TrackChime.Frost.Pin
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Part parts)
set_option Elab.async false
set_option maxHeartbeats 500000

def head (k : Nat) := List.replicate k Part.halve ++ [.skip]

theorem noData (k n : Nat) (l : n≤k) : Snap.assemble (head k) n=false := by
  have b := Snap.once (Divider.every k)
  have y := b.earlier (Nat.lt_of_le_of_lt l Nat.lt_two_pow_self)
  rw [head,Snap.assemble,List.foldl_append,Snap.binary]
  exact Bool.eq_false_iff.mpr y

theorem stops (xs : List Part) (f : Wire) (n : Nat) (g : f n=false) :
    xs.foldl Snap.part f n=false := by
  induction xs generalizing f with
  | nil => exact g
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    cases a <;> simp [Snap.part,Snap.skip,Divider.choose,g]

theorem literal (k i n : Nat) (l : n≤k) (u v : Word) :
    Snap.assemble ((head k++u.map Part.data).take i) n=
      Snap.assemble ((head k++v.map Part.data).take i) n := by
  by_cases g : i≤(head k).length
  · rw [List.take_append_of_le_length g,List.take_append_of_le_length g]
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show (head k).length≤i by omega)
  have b (w : Word) : Snap.assemble ((head k++w.map Part.data).take i) n=false := by
    rw [e,List.take_append,Snap.assemble,List.foldl_append]
    exact stops _ _ _ (noData _ _ l)
  rw [b,b]

variable (p : CTS.Program) (w : Word)

def sectionWire (w : Word) (i : Nat) := Snap.assemble ((parts p w).take i)

theorem identical (i n : Nat) (l : n≤origin p w) :
    sectionWire p (zeros w.length) i n=sectionWire p w i n := by
  unfold sectionWire parts
  rw [widthZero]
  exact literal _ _ _ l _ _

theorem counts (i n : Nat) (l : n≤origin p w+1) :
    Divider.tally (sectionWire p (zeros w.length) i) n=
      Divider.tally (sectionWire p w i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Divider.tally,Divider.tally,identical _ _ _ _ (by omega),ih (by omega)]

theorem equalState (i n : Nat) (l : n≤origin p w+1) :
    Slate.atPulse (sectionWire p (zeros w.length) i) n=
      Slate.atPulse (sectionWire p w i) n := by
  simp only [Slate.atPulse,Divider.slot,counts p w i n l]

theorem sameInput (u n : Nat) (l : n≤origin p w) :
    Grid.input p (zeros w.length) u n=Grid.input p w u n := by
  rw [Grid.input,Grid.input,Slate.widthChain,Slate.widthChain,widthZero]
  exact Prod.ext rfl (identical _ _ (2*u) n l)

theorem booted : boot p (zeros w.length) 0=boot p w 0 := by
  let q (a : Word) := Grid.input p a (origin p a) 0
  have g : q (zeros w.length)=q w := by
    unfold q
    rw [widthZero,sameInput p w _ _ (Nat.zero_le _)]
  exact congrArg (fun z => Slate.inject p z.1 z.2) g

theorem stage (u n : Nat) :
    Slate.loadedAt (parts p w) u n=
      (Fabric.lay (parts p w) u,Slate.atPulse (sectionWire p w (2*u)) n,
        Slate.atPulse (sectionWire p w (2*u+1)) n) := by
  rw [Slate.loadedAt,sectionWire,sectionWire,Slate.extend]
  rfl

end Rule30.TrackChime.Frost.Pin
