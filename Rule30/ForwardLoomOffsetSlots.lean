import Rule30.ForwardLoomOffsetLength

/-! Translate each instruction from one literal site. All skipped
sites, including the hidden branch and all expansion padding, are
irrelevant to this translation. -/
namespace Rule30.SparseTag.Offset

def stride (d : Nat) := 14*2^d
def slots (d : Nat) : Nat → Bits → Bits
  | 0,_ => []
  | k+1,w => (w[stride d-7]?).getD false::slots d k (w.drop (stride d))

def direct (w : Bits) :=
  let d := depth w.length
  slots d (width (amount w.length)) (w.drop (3*stride d))

theorem read (d : Nat) (x : Token) (w : Bits) :
    let u := inputs (Lift.raise d [x])
    ((u++w)[stride d-7]?).getD false=Depth.isU x ∧ (u++w).drop (stride d)=w := by
  let u := inputs (Lift.raise d [x])
  have a : u.length=stride d := by
    rw [show u=inputs (Lift.raise d [x]) from rfl,Lift.widthIn,Lift.width,List.length_cons,
      List.length_nil,Nat.mul_one];rfl
  have p := Nat.two_pow_pos d
  have e : stride d-7<u.length := by rw [a,stride];omega
  refine ⟨?_,by rw [←a,List.drop_left]⟩
  dsimp only
  rw [List.getElem?_append_left e,show u=inputs (Lift.raise d [x]) from rfl,Lift.one]
  have t : (inputs (Depth.group (2^d-1))).length=14*(2^d-1) := by
    rw [Lift.widthIn,Depth.count]
  rw [show inputs (Depth.group (2^d-1)++[x])=
    inputs (Depth.group (2^d-1))++inputs [x] from List.flatMap_append,
    List.getElem?_append_right (by rw [t,stride];omega),t,
    show stride d-7-14*(2^d-1)=7 by unfold stride;omega]
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem translate (d : Nat) (xs : Line) (w : Bits) :
    slots d xs.length (inputs (Lift.raise d xs)++w)=xs.map Depth.isU := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,slots,show x::xs=[x]++xs from rfl,Lift.spread,
      show inputs (Lift.raise d [x]++Lift.raise d xs)=
        inputs (Lift.raise d [x])++inputs (Lift.raise d xs) from List.flatMap_append,
      List.append_assoc,(read ..).1,(read ..).2,ih]
    rfl

theorem selected (d m n : Nat) (b : Bool) : direct (raw d m n b)=pair m n := by
  let a := [some false,some false,some b]
  let x := fields m n
  let u := inputs (Lift.raise d a)
  have g : u.length=3*stride d := by
    rw [show u=inputs (Lift.raise d a) from rfl,Lift.widthIn,Lift.width,
      show a.length=3 from rfl,stride];omega
  have h : raw d m n b=u++(inputs (Lift.raise d x)++inputs (Lift.raise d [none])) := by
    change inputs (Lift.raise d (a++(x++[none])))=_
    rw [Lift.spread,Lift.spread]
    simp [inputs,u]
  rw [direct,length,(recovery ..).1,(recovery ..).2,h,←g,List.drop_left,←frameCount m n,
    translate,fields,letters,List.map_map,show Depth.isU ∘ some=id by funext c;cases c <;> rfl,
    List.map_id]

end Rule30.SparseTag.Offset
