import Rule30.WatchHeadRomMachine

/-!
Total Boolean checks at a proposed duration. All finite search
bounds come from that duration. In particular there is no fixed
table width, rule array or supplied head index.
-/
namespace Rule30.HeadRom
open HeadPilot (q)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound Panel)

def endAt (x : Row) (n : Nat) :=
  !read x (1+5*n) && (List.range n).all fun i => read x (1+5*i)

def popAt (x : Row) (j t : Nat) :=
  !x 12 && (q.clear (5*j) x && x (q.tap (5*j))) && q.firstAt x (q.clear (5*(j+1))) t

def terminalAt (x : Row) (k t : Nat) :=
  !q.clear (5*k) x && q.firstAt x (q.clear (5*k)) t && q.after x t 12

def cyclesAt (j : Nat) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | n+1, x, t => someUpTo t fun a =>
    q.firstAt x (fun y => q.matchesAt y x (5*j)) a && cyclesAt j n (q.after x a) (t-a)

def writeAt (x : Row) (c : Option Counts) (t : Nat) :=
  match c with
  | none => decide (t=0)
  | some a =>
    if x 12 then someUpTo t fun j =>
      (q.clear (5*j) x && x (q.tap (5*j))) && cyclesAt j a.fresh x t
    else someUpTo t fun k =>
      (someUpTo t fun u => terminalAt x (k+1) u) && cyclesAt k a.suffix x t

def eventAt (x : Row) (t : Nat) :=
  someUpTo t fun j => someUpTo t fun a =>
    popAt x j a && someUpTo t fun n => endAt x n && writeAt (q.after x a) (load x n) (t-a)

theorem checkedEnd (x : Row) (n : Nat) : endAt x n=true ↔ End x n := by
  simp [endAt,End,List.all_eq_true]

theorem checkedPop (x : Row) (j t : Nat) : popAt x j t=true ↔ Pop x j t := by
  simp only [popAt,Pop,Panel.touch,Bool.and_eq_true,Bool.not_eq_true',q.probe,and_assoc]

theorem checkedAddress (x : Row) (k t : Nat) : terminalAt x k t=true ↔ Terminal x k t := by
  simp only [terminalAt,Terminal,Bool.and_eq_true,Bool.not_eq_true',q.probe,and_assoc]

theorem checkedCycles (j n : Nat) (x : Row) (t : Nat) :
    cyclesAt j n x t=true ↔ Cycles j n x t := by
  induction n generalizing x t with
  | zero => simp [cyclesAt,Cycles]
  | succ n ih =>
    simp only [cyclesAt,Cycles,anyBound,Bool.and_eq_true,q.probe,Turn,ih]
    constructor
    · rintro ⟨a,u,p,z⟩
      exact ⟨a,t-a,p,by omega,z⟩
    rintro ⟨a,b,p,rfl,z⟩
    exact ⟨a,by omega,p,by rwa [Nat.add_sub_cancel_left]⟩

theorem checkedWrite (x : Row) (c : Option Counts) (t : Nat) :
    writeAt x c t=true ↔ Write x c t := by
  cases c with
  | none => simp [writeAt,Write]
  | some a =>
    rw [writeAt,Write]
    split <;> simp only [anyBound,Bool.and_eq_true,Panel.touch,checkedCycles,checkedAddress]

theorem checked (x : Row) (t : Nat) : eventAt x t=true ↔ Event x t := by
  simp only [eventAt,Event,anyBound,Bool.and_eq_true,checkedPop,checkedEnd,checkedWrite]

end Rule30.HeadRom
