import Rule30.CompassBellCrestLoomRead

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def height (w : Word) := (w.takeWhile (!·)).length/8
def split (h : Nat) : Nat → Word → List Word
  | 0,_ => []
  | n+1,w => w.take (8*stride h)::split h n (w.drop (8*stride h))

def parse (w : Word) :=
  let h := height w
  let v := w.drop (8*h)
  split h (v.length/(8*stride h)) v

theorem early (h : Nat) (xs : Data) :
    ((tape h xs [true]).takeWhile (!·)).length<8 := by
  cases xs
  · exact (show 3<8 by decide)
  case cons p xs =>
    change (((pair h p++row h xs)++body [true]).takeWhile (!·)).length<8
    have z : 0<(sides h false p).length := by rw [prime];have := depthPos h;omega
    rw [pair]
    cases g : sides h false p with
    | nil => rw [g] at z;contradiction
    | cons b u => cases b <;> exact (by first | exact (show 0<8 by decide) |
        exact (show 2<8 by decide))

theorem depthSeed (h : Nat) (xs : Data) : height (seed h xs)=h := by
  have f : (label h).takeWhile (!·)=label h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [label,List.takeWhile_append,show blank.takeWhile (!·)=blank by decide,
        if_pos rfl,ih]
  rw [height,seed,List.takeWhile_append,f,if_pos rfl,List.length_append,labelSize]
  have := early h xs
  omega

theorem slices (h : Nat) (xs : Data) :
    split h xs.length (tape h xs [true])=xs.map (pair h) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change split h (xs.length+1) (pair h p++row h xs++body [true])=_
    rw [List.append_assoc,split,←pairSize h p,List.take_left,List.drop_left,List.map_cons]
    exact congrArg (List.cons (pair h p)) ih

theorem parsed (h : Nat) (xs : Data) : parse (seed h xs)=xs.map (pair h) := by
  have z : 8<8*stride h := by
    cases h <;> rw [stride] <;> omega
  have g : (seed h xs).drop (8*h)=tape h xs [true] := by
    rw [seed,←labelSize h,List.drop_left]
  simp only [parse,depthSeed,g]
  rw [tapeSize,Nat.mul_add,Nat.mul_assoc 8 (stride h) xs.length |>.symm,
    show [true].length=1 by rfl,Nat.mul_one,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt z,Nat.add_zero,slices]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
