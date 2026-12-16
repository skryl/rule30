import Rule30.CopperDamaskControl

/-! The two sets of lanes spell a prefix update and the broadcast-dependent successor of every symbol emitted by that update. -/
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

def room := a.maxOutput c + a.maxOutput c*a.maxOutput c
def countBits := a.n*room a c
def payload (x : α) (q b second : Bool) :=
  if second then (c.output q x).flatMap (c.output b) else c.output q x
def field (x : α) (b : Bool) (j : Nat) (q : Bool) :=
  let second := decide (countBits a c≤j)
  let i := if second then j-countBits a c else j
  decide (((payload c x q b second)[i/a.n]?).map a.id=some (i%a.n))
def kit : Kit α where
  flag := c.flag
  request x q := (c.output q x).any c.flag
  n := countBits a c+countBits a c
  bit := field a c
def offset (second : Bool) (j : Nat) := if second then j+countBits a c else j

theorem fits (q : Bool) (x : α) : (c.output q x).length≤a.maxOutput c :=
  (a.maxOutput_le c).mp (Nat.le_refl _) q x

theorem cost (b : Bool) (w : List α) :
    (w.flatMap (c.output b)).length≤a.maxOutput c*w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := fits a c b x;omega

theorem limit (x : α) (q b second : Bool) :
    (payload c x q b second).length≤room a c := by
  unfold payload room
  have f := fits a c q x
  have h := Nat.le_trans (cost a c b (c.output q x)) (Nat.mul_le_mul_left _ f)
  split <;> omega

theorem inside {j : Nat} (z : j<countBits a c) (second : Bool) :
    offset a c second j<(kit a c).n := by
  change _<countBits a c+countBits a c
  unfold offset;split <;> omega

theorem gateBit {i : Nat} (h : i<room a c) (y : α) :
    a.n*i+a.id y<countBits a c :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ];have := a.bound y;omega :
    a.n*i+a.id y<a.n*(i+1)) (Nat.mul_le_mul_left _ h)

theorem indicated (x : α) (q b second : Bool) {i : Nat} (h : i<room a c) (y : α) :
    field a c x b (offset a c second (a.n*i+a.id y)) q=true ↔
      (payload c x q b second)[i]?=some y := by
  have p := a.bound y
  have z := gateBit a c h y
  have e : decide (countBits a c≤offset a c second (a.n*i+a.id y))=second := by
    cases second <;> simp [offset] <;> omega
  have r : (if second then offset a c second (a.n*i+a.id y)-countBits a c
      else offset a c second (a.n*i+a.id y))=a.n*i+a.id y := by
    cases second <;> simp [offset]
  simp only [field,e,r,Nat.mul_add_div (show 0<a.n by omega),Nat.div_eq_of_lt p,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt p,decide_eq_true_eq,Twill.hot]

theorem branch (q : Bool) (w : List α) :
    choice (kit a c) q w=(Track.sweep c q w).any c.flag := by
  induction w generalizing q with
  | nil => rfl
  | cons x u ih =>
    rw [choice,Track.sweep,List.any_append,ih];rfl

def strips (b second : Bool) (q : Bool) : List α → List (List α)
  | [] => []
  | x::v =>
    let r := q ^^ c.flag x
    payload c x r b second::strips b second r v

theorem sizeStrips (b second q : Bool) (w : List α) :
    (strips c b second q w).length=w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => simp [strips,ih]

theorem selected (b second q : Bool) (u : List α) (x : α) (v : List α) :
    (strips c b second q (u++x::v))[u.length]?=
      some (payload c x (q ^^ acc c.flag u ^^ c.flag x) b second) := by
  induction u generalizing q with
  | nil => simp [strips,acc]
  | cons a u ih =>
    simp only [List.cons_append,strips,List.length_cons,List.getElem?_cons_succ,ih,
      Twill.consAcc,Bool.xor_assoc]

theorem compose (b second q : Bool) (w : List α) :
    (strips c b second q w).flatten=
      if second then (Track.sweep c q w).flatMap (c.output b) else Track.sweep c q w := by
  induction w generalizing q with
  | nil => simp [strips,Track.sweep]
  | cons x w ih =>
    rw [strips,List.flatten_cons,ih,Track.sweep]
    cases second <;> simp [payload]

end Rule30.Copper.Damask
