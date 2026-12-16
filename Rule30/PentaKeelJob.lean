import Rule30.PentaSailRun

/-! A one-way reader for one physical ray after a finite westward scan.
The queue of masked bits is carried by the external date. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

inductive Mode where
  | probe (last : Bool) (first : Option Bool)
  | live (used pending : Nat)
deriving DecidableEq

structure Job where
  j : Nat
  r : Nat
  tape : Word
  mode : Mode
deriving DecidableEq

def probe (j r : Nat) (v : Word) (last : Bool) (first : Option Bool := none) : Job :=
  ⟨j,r,v,.probe last first⟩

def service (j r : Nat) (v : Word) (k n : Nat) : Job :=
  ⟨j,r,v,.live k n⟩

def start := probe 0 0 [] false

def done (c : Job) : Bool :=
  match c.mode with
  | .probe .. => false
  | .live _ n => n==0 && c.tape.isEmpty

def slot (r i : Nat) := (i+1-r/2)%2^(r+1)

def phase (c : Job) : Nat :=
  match c.mode with
  | .probe _ none => 0
  | .probe _ (some _) => 2^c.r
  | .live k 0 => slot c.r k+2^c.r*(c.tape.head?.getD false).toNat
  | .live k (_+1) => slot c.r (k+c.tape.length)

def commit (c : Job) (last b : Bool) : Job :=
  if last then service c.j c.r c.tape 0 0
  else if c.r%2=0 then probe c.j (c.r+1) c.tape (!b)
  else probe c.j (c.r+1) (c.tape++[b]) false

def appendBit (p : CTS.Program) (k n : Nat) :=
  let w := Veil.issue p (k-1) true
  w.getD (w.length-n) false

def action (p : CTS.Program) (c : Job) (b : Bool) : Job :=
  match c.mode with
  | .probe f none => probe c.j c.r c.tape f (some b)
  | .probe f (some a) =>
    if a=b then probe (c.j+1) c.r c.tape f else commit c f a
  | .live k 0 => service c.j c.r c.tape.tail (k+1) (Veil.issue p k b).length
  | .live k (n+1) =>
    service c.j c.r (c.tape++[appendBit p k (n+1) ^^ b]) k n

theorem rayMove (p : CTS.Program) (c : Job) (b : Bool) :
    c.j≤(action p c b).j ∧ (action p c b).j≤c.j+1 := by
  rcases c with ⟨j,r,v,(_|_)⟩
  · rename_i l o
    cases o with
    | none => simp [action,probe]
    | some a =>
      simp only [action,commit]
      repeat' split
      all_goals simp [service,probe]
  · rename_i k n
    cases n <;> simp [action,service]

def enc : Word → Nat
  | [] => 0
  | a::v => 1+a.toNat+2*enc v

def dec (n : Nat) : Word :=
  if h : n>0 then decide ((n-1)%2=1)::dec ((n-1)/2) else []
termination_by n
decreasing_by omega

theorem inverse (v : Word) : dec (enc v)=v := by
  induction v with
  | nil => rw [enc,dec];simp
  | cons a v ih =>
    have l : a.toNat≤1 := by cases a <;> decide
    rw [enc,dec,dif_pos (by omega),
      show (1+a.toNat+2*enc v-1)/2=enc v by omega,
      show (1+a.toNat+2*enc v-1)%2=a.toNat by omega,ih]
    cases a <;> rfl

def header : Mode → Nat × Nat × Nat
  | .probe f a => (a.elim 0 (fun b => 1+b.toNat), f.toNat, 0)
  | .live k n => (3,k,n)

def mode (a k n : Nat) : Mode :=
  if a=3 then .live k n
  else .probe (decide (k=1)) (if a=0 then none else some (decide (a=2)))

theorem unpack (m : Mode) : mode (header m).1 (header m).2.1 (header m).2.2=m := by
  cases m with
  | live => rfl
  | probe l o =>
    cases l <;> rcases o with _|(_|_) <;> rfl

def fields (c : Job) : List Nat :=
  let h := header c.mode
  [phase c,c.j,c.r,enc c.tape,h.1,h.2.1,h.2.2]

def assemble (v : List Nat) : Job :=
  ⟨v.getD 1 0,v.getD 2 0,dec (v.getD 3 0),mode (v.getD 4 0) (v.getD 5 0) (v.getD 6 0)⟩

theorem restore (c : Job) : assemble (fields c)=c := by
  simp only [assemble,fields,List.getD_cons_succ,List.getD_cons_zero,inverse,unpack]

end Rule30.Penta.Keel
