import Rule30.BobbinLogicReturnCallsTag

/-! Local obligations for a controller with no prescribed horizon.
Only the head and first gap may pool their output. The last gap
also writes the whole new appendant and its controls. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
open HiddenTile.Ivy.Fifo (Word table takeOne)
open Drift (Sends)
open Cell (bit)
set_option Elab.async false

def port (first b : Bool) (i : Nat) :=
  if first ∧ i=0 then leave b else eastPath b

def finish (b : Bool) (n i : Nat) :=
  if i=n then exit b else eastPath b

def Flow (first b : Bool) (n : Nat) (f g : Code) :=
  ∀i,i≤n → Sends (port first b i) (f i) (finish b n i) (g i)

def required (b : Bool) (n : Nat) (w : Word) (g : Code) :=
  append n (if b then w else []) g

def Transfers (b : Bool) (n : Nat) (w : Word) (f g : Code) :=
  ∃u v,u++v=required b n w g 0 ∧
    Sends (westPath b) (f 0) (enter b) u ∧
    Flow true b n (tail f) (place v (tail (required b n w g)))

variable {first b : Bool} {f g : Code} {n : Nat} {w : Word}

theorem Flow.send (ys : Word) (h : Flow first b ys.length f g) :
    Sends (port first b 0) (row f ys) (exit b) (row g ys) := by
  induction ys generalizing first f g with
  | nil => exact h 0 (Nat.le_refl _)
  | cons d ys ih =>
    have a := h 0 (Nat.zero_le _)
    rw [finish,List.length_cons,if_neg (Nat.zero_ne_add_one _)] at a
    have k : Flow false b ys.length (tail f) (tail g) := by
      intro i e
      have r := h (i+1) (Nat.succ_le_succ e)
      simpa only [tail,port,finish,List.length_cons,Nat.succ.injEq,
        Nat.succ_ne_zero,and_false,Bool.false_eq_true,false_and,if_false] using r
    exact (a.join (eastHold b d)).join (ih k)

theorem merge (ys : Word) {a d : Tape} (e : a++d=g 0) :
    a++row (place d (tail g)) ys=row g ys := by
  cases ys with
  | nil => exact e
  | cons b ys =>
    change a++(d++bit b++row (tail g) ys)=g 0++bit b++row (tail g) ys
    rw [←List.append_assoc,←List.append_assoc,e]

theorem Transfers.step (ys : Word) (h : Transfers b ys.length w f g) :
    turns (load f (b::ys)) 12=load g (takeOne w (b::ys)) := by
  obtain ⟨u,v,a,m,l⟩ := h
  have y := (m.join (pop b)).join (l.send ys)
  have z := Scale.closes (p:=0) (q:=0) (i:=westPath b)
    (a:=row f (b::ys)) (by rw [row,y.1];cases b <;> rfl)
  rw [row,y.2,List.append_nil,merge ys a,required,appended,
    show (westPath b).length=12 by cases b <;> rfl] at z
  rw [load,row,z,load,takeOne]
  cases b <;> simp

theorem Transfers.live (h : Transfers b n w f g) : f 0≠[] := by
  obtain ⟨_,_,_,a,_⟩ := h
  intro e
  rw [e] at a
  have t := (Sends.empty _).1.symm.trans a.1
  exact (show westPath b≠enter b by cases b <;> decide) t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
