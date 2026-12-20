import Rule30.BobbinLogicReturnCallsBase25Select

/-! The passive population can become the new active stack in one call.
Otherwise it grows by a power of 25. The same controls work for all
values of both populations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open Action (rep)
open Drift (Sends convert realizes)
open Tail (idle shifts Program)
set_option Elab.async false
set_option maxRecDepth 24000

def grow : Tape := [3,3,4,2,4,4,4,4,4,4,4,3,2,4,1,3,1,0,4,2,4,4,4,4,4,4,4,4,4,1,2,4,4,4,1,4,1,1,4,4,1]

theorem turnOver : Sends grow [2] grow block := by
  apply Reel.sound
  decide +kernel

def window : Mode → Nat → Nat → Tape
  | some _,q,n => shifts (2*n) ++ idle (17+2*q-74*n)
  | none,q,_ => idle (17+2*q-41) ++ grow

def passive (m : Mode) (q n : Nat) := signal m ++ window m q n

def spare : Mode → Nat → Nat → Tape
  | some _,n,y => Reel.ticks 2 (25^n*y)
  | none,_,y => rep block y

theorem push (m : Mode) (q n y : Nat) :
    Sends (passive m q n) (Reel.ticks 2 y) (passive m q n) (spare m n y) := by
  cases m with
  | none =>
    exact Scale.copies ((through none).thenRun
      ((Tail.fixed (17+2*q-41)).thenRun turnOver)) y
  | some b =>
    have k := (Tail.scaled (2*n)).thenRun
      (Reel.copies (Tail.fixed (17+2*q-74*n)) (5^(2*n)))
    rw [spare,Reel.ticks,Reel.ticks,Action.rep.mul,
      show 25^n=5^(2*n) by rw [Nat.pow_mul]]
    exact Scale.copies ((through (some b)).thenRun k) y

def afterIn (m : Mode) (q : Nat) :=
  (trail m).drop 28 ++ wait q ++ [final m]

def afterOut (m : Mode) (q : Nat) :=
  (leading m).tail.drop 28 ++ wait q ++ [final m,0]

theorem splitIn (m : Mode) (q : Nat) : output m q=start m++afterIn m q := by
  simp only [start,afterIn,output,←List.append_assoc,List.take_append_drop]

theorem splitOut (m : Mode) (q : Nat) : exit m q=stop m++afterOut m q := by
  simp only [stop,afterOut,exit,←List.append_assoc,List.take_append_drop]

def Fits (q : Nat) (n : Mode → Nat) :=
  41≤17+2*q ∧ ∀b,74*n (some b)≤17+2*q

variable {q : Nat} {n : Mode → Nat} {c : Program} {f : Mode → Program}

theorem lengths (h : Fits q n) (m : Mode) :
    (afterIn m q).length=(window m q (n m)).length ∧
    (window m q (n m)).length=(afterOut m q).length := by
  have a : ((trail m).drop 28).length=16 := by
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  have b : ((leading m).tail.drop 28).length=15 := by
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  have d : (window m q (n m)).length=17+2*q := by
    cases m with
    | none =>
      rw [window,List.length_append,idle,List.length_replicate,show grow.length=41 by rfl]
      have := h.1
      omega
    | some x =>
      rw [window,List.length_append,idle,List.length_replicate,Tail.width]
      have := h.2 x
      omega
  simp only [afterIn,afterOut,List.length_append,List.length_cons,List.length_nil,
    a,b,waitSize,d]
  omega

def Works (q : Nat) (n : Mode → Nat) (c : Program) (f : Mode → Program) :=
  ∀m,Sends (output m q) c.middle (passive m q (n m)) (f m).middle ∧
    Sends (passive m q (n m)) c.last (exit m q) (f m).last

def compile (q : Nat) (n : Mode → Nat) (f : Mode → Program) : Program :=
  ⟨choose3 false (fun m => convert (afterIn m q) (window m q (n m)) (f m).middle),
    choose3 true (fun m => convert (window m q (n m)) (afterOut m q) (f m).last)⟩

theorem ready (h : Fits q n) (f : Mode → Program) :
    Works q n (compile q n f) f := by
  intro m
  obtain ⟨a,b⟩ := lengths h m
  rw [splitIn,splitOut]
  have u := dispatch false
    (fun i => convert (afterIn i q) (window i q (n i)) (f i).middle) m
  have v := dispatch true
    (fun i => convert (window i q (n i)) (afterOut i q) (f i).last) m
  exact ⟨u.thenRun (realizes _ _ _ a),v.thenRun (realizes _ _ _ b)⟩

def loaded (c : Program) (x y : Nat) :=
  (⟨0,rep block x ++ c.middle ++ Reel.ticks 2 y ++ c.last⟩ : State)

theorem run (h : Works q n c f) (m : Mode) (x y : Nat) :
    turns (loaded c (count m x) y) (duration q) =
      ⟨0,rep block (if m.isSome then x else 0) ++ (f m).middle ++
        spare m (n m) y ++ (f m).last⟩ := by
  obtain ⟨a,b⟩ := h m
  have z := (((pop m q x).join a).join (push m q (n m) y)).join b
  have e := Scale.closes (p:=0) (q:=0) (i:=input m q)
    (a:=rep block (count m x) ++ c.middle ++ Reel.ticks 2 y ++ c.last)
    (by rw [z.1];exact closed m q)
  rw [z.2,size] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
