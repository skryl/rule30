import Rule30.TrackSpoolSecondReach

/-! Raw X and Y tapes after each of the two dependent sweeps.
Each potential write has its own sites. Discard only completely
zero sections. For Y the physical cursor selects the phase-zero
or phase-four script, which differ on a one letter. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

namespace Rail
def paired (second p : Bool) : Rail → Bool
  | early => !second || p
  | last => !second
  | middle | single => false
def count (second p : Bool) (n : Nat) : Rail → Nat
  | early => if second && p then n*4 else n*2
  | last => n*2
  | middle => if second then n/2 else n
  | single => if second then 0 else 1

theorem bounds (v : Rail) {n : Nat} (a : 0<n) (second p : Bool) :
    v.count second p n≤4*n ∧ (v=.middle → v.count second p n≤n) := by
  cases v <;> cases second <;> cases p <;> simp [count] <;> omega
end Rail

def length (p y pair : Bool) :=
  if !p && y && pair then 24 else Depth.span y pair
def high (p y pair : Bool) (k : Nat) :=
  if !p && y && pair then (if k=2 then some 0 else if k=15 then some 1 else none)
  else Depth.mark y pair k
def slice (w : Reach) (x : Row) (z : Int) (s r : Nat) (v : Rail) (i : Nat) (p y both : Bool) :=
  Window.trim ((List.range (length p y both)).map fun k =>
    let pos := match high p y both k with
      | some j => w.address z r i j v
      | none => v.pad z i k
    x (pos+s))

def item (p y both : Bool) := Lanes.text p y (if both then pair else [false])

theorem code (p y both lit : Bool) :
    Window.trim ((List.range (length p y both)).map
      (fun k => (high p y both k).isSome && lit))=if lit then item p y both else [] := by
  cases p <;> cases y <;> cases both <;> cases lit <;> decide +kernel

theorem limit (p y both : Bool) : length p y both≤48 := by
  cases p <;> cases y <;> cases both <;> decide

theorem below {p y both : Bool} {i j : Nat} (a : i<length p y both)
    (k : high p y both i=some j) : j<5 := by
  have u : ∀ p y both : Bool,∀ i : Fin (length p y both),
      (high p y both i.val).getD 0<5 := by decide +kernel
  have h := u p y both ⟨i,a⟩
  rw [k] at h;exact h

variable {w : Reach} {x : Row} {z : Int} {s r i j n : Nat} {b : Bool} {u : Count} {bs : Word}

theorem one (h : Live x s z u r (b::bs)) (v : Rail) (q : 192*(i+1)≤r)
    (c : w.Works n u b) (l : v=.middle → i<n) (p y both : Bool) :
    slice w (run x s) z s r v i p y both=if v.bit u b then item p y both else [] := by
  rw [slice,←code]
  apply congrArg Window.trim
  apply List.map_congr_left
  intro k m
  have a := List.mem_range.mp m
  dsimp only
  cases e : high p y both k with
  | none => exact cleared h v q (Nat.lt_of_lt_of_le a (limit _ _ _))
  | some j =>
    have t := below a e
    exact Reach.raw h v (j:=j) c (by omega) l

theorem repeated (p y both : Bool) (n : Nat) :
    many (item p y both) n=Lanes.text p y (if both then letters n else Choice.zeros n) := by
  induction n with
  | zero => cases both <;> cases y <;> rfl
  | succ n ih =>
    have e : (if both then letters (n+1) else Choice.zeros (n+1))=
        (if both then pair else [false])++(if both then letters n else Choice.zeros n) := by
      cases both <;> rfl
    rw [many,e,Lanes.text_append,ih];rfl

def group (w : Reach) (x : Row) (z : Int) (s r n : Nat) (second p q y : Bool) (v : Rail) :=
  (List.range (v.count second p n)).flatMap fun i =>
    slice w x z s r v i q y (v.paired second p)
def text (n : Nat) (second p : Bool) (v : Rail) :=
  if v.paired second p then letters (v.count second p n)
  else Choice.zeros (v.count second p n)

theorem groupRead (h : Live x s z u r (b::bs)) (v : Rail)
    (a : 0<n) (c : w.Works n u b) (t : 768*n≤r) (second p q y : Bool) :
    group w (run x s) z s r n second p q y v=
      if v.bit u b then Lanes.text q y (text n second p v) else [] := by
  have g := v.bounds a second p
  rw [group,Depth.repeatBank _ (if v.bit u b then item q y (v.paired second p) else []) _
    (fun i w => one h v (by omega) c (fun e => by have := g.2 e;omega) _ _ _)]
  cases v.bit u b <;> simp only [Bool.false_eq_true,↓reduceIte,Depth.noBits,repeated,text]

def sectionWith (w : Reach) (x : Row) (z : Int) (s r n : Nat) (second p q y : Bool) :=
  group w x z s r n second p q y .early ++ group w x z s r n second p q y .middle ++
  group w x z s r n second p q y .last ++ group w x z s r n second p q y .single

theorem readWith (h : Live x s z u r (b::bs))
    (a : 0<n) (c : w.Works n u b) (t : 768*n≤r) (second p q y : Bool) :
    sectionWith w (run x s) z s r n second p q y=
      Lanes.text q y (if second then write n p u b else Depth.writes n u.p b) := by
  have w := (Count.parts h.1).1
  simp only [sectionWith,groupRead h _ a c t]
  cases u <;> cases b <;> cases second <;> cases p <;>
    simp [Rail.bit,Count.step,Count.clear,Count.p,mid,late,stopOne,text,Rail.paired,
      Rail.count,Count.valid,write,Depth.writes] at w ⊢ <;>
    first | rfl | contradiction | cases y <;> rfl

def sectionAt := sectionWith .transient

theorem readSection (h : Live x s z u r (b::bs))
    (a : 0<n) (c : n≤8) (t : 768*n≤r) (second p q y : Bool) :
    sectionAt (run x s) z s r n second p q y=
      Lanes.text q y (if second then write n p u b else Depth.writes n u.p b) :=
  readWith (w:=.transient) h a c t second p q y

end Rule30.TrackSpool.Second
