import Rule30.BobbinLogicTailAdapter
import Rule30.BobbinLogicTailCode

/-! A single call distinguishes the empty stack and the two data
digits. The end case transfers an arbitrary number of passive records.
The two other cases multiply them by a chosen power of five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
open Drift (Sends convert realizes)
open Ages (units digit)
set_option Elab.async false
set_option maxRecDepth 12000

def window : Mode → Nat → Nat → Tape
  | some _,q,n => shifts n ++ idle (68+q-37*n)
  | none,q,_ => idle (60+q) ++ Ages.suffix

def passive (m : Mode) (q n : Nat) := Triple.path m ++ window m q n

theorem size (m : Mode) (q : Nat) : (input m q).length=81+q := by
  have p : (top m).length=73 := by cases m with
    | none => rfl
    | some b => cases b <;> rfl
  have e : (finish m).length=8 := by cases m <;> rfl
  rw [input,List.length_append,List.length_append,p,e,idle,List.length_replicate]
  omega

theorem closed (m : Mode) (q : Nat) : 3::exit m q = input m q ++ [3] := by
  rw [input,exit]
  cases m <;> rfl

theorem fits (m : Mode) {q n : Nat} (h : 37*n≤68+q) :
    (source m q).length=(window m q n).length ∧
    (window m q n).length=(sink m q).length := by
  have a : (early m).length=60 := by cases m with
    | none => rfl
    | some b => cases b <;> rfl
  have b : (late m).length=59 := by cases m with
    | none => rfl
    | some b => cases b <;> rfl
  have f : (finish m).length=8 := by cases m <;> rfl
  have g : (window m q n).length=68+q := by
    cases m <;> simp only [window,List.length_append,width,idle,List.length_replicate,
      show Ages.suffix.length=8 by rfl] <;> omega
  simp only [source,sink,List.length_append,List.length_cons,List.length_nil,
    a,b,f,g,idle,List.length_replicate]
  omega

def Works (q : Nat) (n : Mode → Nat) (c : Program) (f : Mode → Program) :=
  ∀m, Sends (output m q) c.middle (passive m q (n m)) (f m).middle ∧
      Sends (passive m q (n m)) c.last (exit m q) (f m).last

def compile (q : Nat) (n : Mode → Nat) (f : Mode → Program) : Program :=
  ⟨left ++ Triple.dispatch fun m => convert (source m q) (window m q (n m)) (f m).middle,
    (Triple.dispatch fun m => convert (window m q (n m)) (sink m q) (f m).last) ++ right⟩

theorem ready {q : Nat} {n : Mode → Nat} (h : ∀m,37*n m≤68+q) (f : Mode → Program) :
    Works q n (compile q n f) f := by
  intro m
  obtain ⟨a,b⟩ := fits m (h m)
  have u := Triple.choose m fun d => convert (source d q) (window d q (n d)) (f d).middle
  have v := Triple.choose m fun d => convert (window d q (n d)) (sink d q) (f d).last
  have z := (v.thenRun (realizes _ _ _ b)).join (joinRight m q)
  rw [List.append_nil] at z
  exact ⟨(joinLeft m q).join (u.thenRun (realizes _ _ _ a)),z⟩

def count : Mode → Nat → Nat
  | none,_ => 0
  | some b,x => 5*x+digit b

def spare : Mode → Nat → Nat → Tape
  | none,_,y => units y
  | some _,n,y => Reel.ticks 2 (5^n*y)

theorem pop (m : Mode) (q x : Nat) :
    Sends (input m q) (units (count m x)) (output m q) (units (if m.isSome then x else 0)) := by
  cases m with
  | none => exact Sends.empty _
  | some b =>
    have a := ((Ages.head' b).thenRun (Sends.empty (idle q))).thenRun (Sends.empty Ages.suffix)
    have z := ((Ages.bulk' b).thenRun (fixed q)).thenRun Ages.grows
    have r : Sends (output (some b) q) (units (5*x)) (output (some b) q) (units x) := by
      rw [units,Action.rep.mul]
      exact Scale.copies z x
    rw [count,Nat.add_comm,units,Action.rep.add]
    exact a.join r

theorem push (m : Mode) (q n y : Nat) :
    Sends (passive m q n) (Reel.ticks 2 y) (passive m q n) (spare m n y) := by
  cases m with
  | none => exact Scale.copies ((Triple.through none).thenRun
        ((fixed (60+q)).thenRun Ages.grows)) y
  | some b =>
    have t := (scaled n).thenRun (Reel.copies (fixed (68+q-37*n)) (5^n))
    rw [spare,Reel.ticks,Reel.ticks,Action.rep.mul]
    exact Scale.copies ((Triple.through (some b)).thenRun t) y

variable {q : Nat} {n : Mode → Nat} {c : Program} {f : Mode → Program}

theorem run (h : Works q n c f) (m : Mode) (x y : Nat) :
    turns (loaded c (count m x) y) (81+q) =
      ⟨3, (units (if m.isSome then x else 0) ++ (f m).middle ++
        spare m (n m) y ++ (f m).last)⟩ := by
  obtain ⟨a,b⟩ := h m
  have z := (((pop m q x).join a).join (push m q (n m) y)).join b
  have e := Scale.closes (p:=3) (q:=3) (i:=input m q)
    (a:=units (count m x) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [z.1];exact closed m q)
  rw [z.2,size] at e
  exact e

def echoOut (c target : Program) : Mode → Program
  | some b => ⟨c.middle ++ Reel.ticks 2 (digit b), c.last⟩
  | none => ⟨[],target.middle ++ target.last⟩

def Echoes (c target : Program) := Works 0 (fun _ => 1) c (echoOut c target)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
