import Rule30.DoubleRelayBobbinScriptDeckCell
import Rule30.DoubleRelayBobbinTrackAlphabet

/-! Concrete numbering of all deck cells. Each program label has
12 plain items, a seam, 12 held items and two possible reports. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
set_option Elab.async false

def itemCode : Item → Fin 12
  | .reg none => 0
  | .reg (some .X) => 1
  | .reg (some .Y) => 2
  | .reg (some .Z) => 3
  | .bit r u c => ⟨4+4*r.toNat+2*u.toNat+c.toNat,by cases r <;> cases u <;> cases c <;> decide⟩

def itemRead (i : Fin 12) : Item :=
  match i.val with
  | 0 => .reg none
  | 1 => .reg (some .X)
  | 2 => .reg (some .Y)
  | 3 => .reg (some .Z)
  | j => .bit (decide (8≤j)) (decide (j/2%2=1)) (decide (j%2=1))

theorem itemRound (a : Item) : itemRead (itemCode a)=a := by
  cases a with
  | reg a => cases a with
    | none => rfl
    | some b => cases b <;> rfl
  | bit r u c => cases r <;> cases u <;> cases c <;> decide

theorem itemFull (i : Fin 12) : itemCode (itemRead i)=i := by decide +revert +kernel

variable {Q : Type} {n : Nat}

def label : Cell Q → Q
  | .plain q _ | .seam q | .held q _ | .report q _ => q

def part : Cell Q → Fin 27
  | .plain _ a => ⟨(itemCode a).val,by have := (itemCode a).isLt;omega⟩
  | .seam _ => 12
  | .held _ a => ⟨13+(itemCode a).val,by have := (itemCode a).isLt;omega⟩
  | .report _ b => if b then 26 else 25

def fromPart (q : Q) (i : Fin 27) : Cell Q :=
  if h : i.val<12 then .plain q (itemRead ⟨i.val,h⟩)
  else if i.val=12 then .seam q
  else if h : i.val<25 then .held q (itemRead ⟨i.val-13,by omega⟩)
  else .report q (decide (i.val=26))

theorem partRound (x : Cell Q) : fromPart (label x) (part x)=x := by
  cases x with
  | plain q a => simp [label,part,fromPart,(itemCode a).isLt,itemRound]
  | seam q => rfl
  | held q a =>
    have h : 13+(itemCode a).val<25 := by have := (itemCode a).isLt;omega
    simp [label,part,fromPart,h,show ¬13+(itemCode a).val<12 by omega,
      show 13+(itemCode a).val≠12 by omega,itemRound]
    exact (congrArg itemRead (show (⟨13+(itemCode a).val-13,by omega⟩ : Fin 12)=itemCode a from
      Fin.ext (by simp;omega))).trans (itemRound a)
  | report q b => cases b <;> rfl

def cellCode (code : Q → Fin n) (x : Cell Q) : Fin (27*n) :=
  ⟨27*(code (label x)).val+(part x).val,by
    have := (code (label x)).isLt
    have := (part x).isLt
    omega⟩

def cellRead (read : Fin n → Q) (i : Fin (27*n)) : Cell Q :=
  fromPart (read ⟨i.val/27,by omega⟩) ⟨i.val%27,by omega⟩

theorem cellRound (code : Q → Fin n) (read : Fin n → Q) (inv : ∀q,read (code q)=q)
    (x : Cell Q) : cellRead read (cellCode code x)=x := by
  have a : (cellCode code x).val/27=(code (label x)).val := by
    simp only [cellCode]
    have := (part x).isLt
    omega
  have b : (cellCode code x).val%27=(part x).val := by
    simp only [cellCode]
    have := (part x).isLt
    omega
  rw [cellRead,show (⟨(cellCode code x).val/27,by omega⟩ : Fin n)=code (label x) from Fin.ext a,
    inv,show (⟨(cellCode code x).val%27,by omega⟩ : Fin 27)=part x from Fin.ext b,partRound]

def symbols (code : Q → Fin n) (read : Fin n → Q) (inv : ∀q,read (code q)=q) :
    Track.Alphabet (Cell Q) where
  n := 27*n
  id x := (cellCode code x).val
  bound x := (cellCode code x).isLt
  inj x y h := by
    have e : cellCode code x=cellCode code y := Fin.ext h
    rw [←cellRound code read inv x,e,cellRound code read inv]
  all := List.ofFn (cellRead read)
  complete x := List.mem_ofFn.mpr ⟨cellCode code x,cellRound code read inv x⟩

end Rule30.DoubleRelay.Bobbin.Script.Deck
