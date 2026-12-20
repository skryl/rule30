import Rule30.BobbinRelayShadowClock

/-!
A four-tick AND controls a later scan of an arbitrary independent
operand tape. The diagnostic overwrites one generated cell at the
origin, leaving every other site intact. The first four inverse
layers synchronize before the operand tape. The fifth keeps the bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
open RingScan Carry
set_option Elab.async false

def header (a b : Bool) : Tape :=
  fun i => (0x31c004+a.toNat+2*b.toNat).testBit i

def body (a b : Bool) (s : Tape) : Tape :=
  fun i => if i<30 then header a b i else s (i-30)

def edit (x : Tape) (v : Bool) : Tape :=
  fun i => if i=4 then v else steps x 4 i

def key (v : Bool) := if v then hot else cold

def drop (x : Tape) (n : Nat) : Tape := fun i => x (n+i)

def carry (q : Carry) (s : Tape) : Nat → Carry
  | 0 => q
  | i+1 => (carry q s i).next (s i)

def send (q : Carry) (s : Tape) : Tape := fun i => (carry q s (i+1)).bit

theorem raw (a b : Bool) (s : Tape) :
    body a b s 0=a ∧ body a b s 1=b ∧ drop (body a b s) 30=s := by
  have h (a b : Bool) : header a b 0=a ∧ header a b 1=b := by decide +revert +kernel
  refine ⟨(h _ _).1,(h _ _).2,?_⟩
  funext i
  simp [drop,body,show ¬30+i<30 by omega,show 30+i-30=i by omega]

theorem held (a b : Bool) (s : Tape) (i : Nat) (lo : 2≤i) (hi : i<30) :
    body a b s i=(0x31c004:Nat).testBit i := by
  have check (a b : Bool) (i : Fin 30) :
      2 ≤ i.val → header a b i.val=(0x31c004:Nat).testBit i.val := by
    decide +revert +kernel
  exact (if_pos hi).trans (check a b ⟨i,hi⟩ lo)

theorem through {x y : Tape} {n : Nat} (eq : ∀ i<n,x i=y i)
    (t i : Nat) (hi : i<n) : steps x t i=steps y t i := by
  induction t generalizing i with
  | zero => exact eq i hi
  | succ t ih =>
    rw [steps,steps]
    match i with
    | 0 => exact ih _ hi
    | 1 => rw [push,push,ih _ hi,ih _ (by omega)]
    | i+2 => rw [push,push,ih _ hi,ih _ (by omega),ih _ (by omega)]

theorem live (a b : Bool) (s : Tape) : steps (body a b s) 4 4=(a && b) := by
  have h (a b : Bool) : steps (header a b) 4 4=(a && b) := by decide +revert +kernel
  exact (through (n:=30) (fun _ l => if_pos l) 4 4 (by decide)).trans (h a b)

theorem generated (a b : Bool) (s : Tape) :
    run (row (body a b s)) 4 0=(a && b) := by
  have h := live a b s
  rw [← run_eq] at h
  exact h

theorem clean (x : Tape) (n : Nat) (h : x n=false) (g : x (n+1)=false) :
    drop (push x) (n+2)=push (drop x (n+2)) := by
  funext i
  match i with
  | 0 => simp [drop,push,h,g]
  | 1 => simp [drop,push,g]
  | i+2 =>
    rfl

theorem forward (x : Tape) (n t : Nat) (hn : 2≤n)
    (clear : ∀ i, i<n → n≤i+2*t → x i=false) :
    drop (steps x t) n=steps (drop x n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [steps,steps,← ih (fun i a b => clear _ a (by omega))]
    have quiet (t : Nat) (i : Nat) (hi : i<n)
        (h : ∀ j, j ≤ i → i ≤ j+2*t → x j=false) : steps x t i=false := by
      clear clear ih
      induction t generalizing i with
      | zero => exact h _ (by omega) (by omega)
      | succ t ih =>
        rw [steps]
        have f (j : Nat) (l : j ≤ i) (r : i≤j+2) :
            steps x t j=false := ih j (by omega) (fun k a b => h _ (by omega) (by omega))
        match i with
        | 0 => exact f _ (by omega) (by omega)
        | 1 => rw [push,f 1 (by omega) (by omega),f 0 (by omega) (by omega)];rfl
        | i+2 => rw [push,f _ (by omega) (by omega),f _ (by omega) (by omega),
                      f _ (by omega) (by omega)];rfl
    match n with
    | 0 | 1 => omega
    | n+2 =>
      exact clean _ n
        (quiet _ _ (by omega) (fun i a b => clear _ (by omega) (by omega)))
        (quiet _ _ (by omega) (fun i a b => clear _ (by omega) (by omega)))

theorem fresh (a b : Bool) (s : Tape) (v : Bool) :
    drop (edit (body a b s) v) 30=steps s 4 := by
  have clear (i : Nat) (l : i<30) (r : 30≤i+2*4) : body a b s i = false := by
    have h (i : Fin 30) : 22≤i.val → (0x31c004:Nat).testBit i.val=false := by
      decide +revert +kernel
    exact (held a b s i (by omega) l).trans (h ⟨i,l⟩ (by dsimp;omega))
  have e := forward (body a b s) 30 4 (by decide) clear
  rw [(raw a b s).2.2] at e
  rw [← e]
  funext i
  exact if_neg (by omega : 30+i ≠ 4)

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
