import Rule30.TrackSpoolDecideRank

/-! An executable finite stopping test. No limit on the tape size
or number of turns is supplied to this procedure. The extra leading
bit of the rank allows an arbitrary plain input beginning with 1. -/
namespace Rule30.TrackSpool.Settle
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def ready (r p : Bool) (v : Tokens) := r && p && cold v == 0

def widthLeft (r p : Bool) (v : Tokens) := if p then 0 else (decode r v).length
def rank (r p : Bool) (v : Tokens) := (loose r v,hot v,cold v,widthLeft r p v)
abbrev Below := Prod.Lex (· < · : Nat → Nat → Prop)
  (Prod.Lex (· < · : Nat → Nat → Prop)
    (Prod.Lex (· < · : Nat → Nat → Prop) (· < · : Nat → Nat → Prop)))

theorem positive (r : Bool) (v : Tokens) (ne : v≠[]) : 0<(decode r v).length := by
  cases v with
  | nil => contradiction
  | cons a v =>
    rw [decode,List.flatMap_cons,List.length_append]
    apply Nat.add_pos_left
    cases a with
    | zero => exact Nat.zero_lt_one
    | succ a =>
      cases r
      · exact Nat.succ_pos _
      change 0<(letters (a+1)).length
      rw [letters,width]
      exact Nat.mul_pos (by decide) (by omega)

theorem shorter (d : Nat) (r : Bool) (v : Tokens) (ne : v≠[]) :
    widthLeft false (scan d r false false v).1 (scan d r false false v).2 <
      widthLeft r false v := by
  have h := commute d r false false v
  change (driver d).turn (false,decode r v)=_ at h
  rw [driver,Track.halve] at h
  have f := congrArg Prod.fst h
  have s := congrArg Prod.snd h
  dsimp only at f s
  have l := positive r v ne
  simp only [widthLeft,←f,←s,Bool.false_eq_true,↓reduceIte,Track.thin_length,
    decide_eq_true_eq]
  split <;> omega

theorem decrease (d : Nat) (r p : Bool) (v : Tokens)
    (ne : v≠[]) (u : ready r p v≠true) :
    Below (rank p (scan d r p p v).1 (scan d r p p v).2) (rank r p v) := by
  cases p
  · have g := guard d r v
    have h := bound d r false false v
    have t := shorter d r v ne
    unfold Weak at h
    simp only [Below,rank,Prod.lex_def]
    omega
  have c : r=false ∨ cold v≠0 := by
    cases r <;> simp [ready] at u ⊢ <;> exact u
  have h := upper d r v ne c
  unfold Strong at h
  simp only [Below,rank,Prod.lex_def,show ∀w,loose true w=0 from fun _ => rfl]
  omega

/-- The flag means empty. The counter gives the first classified turn,
including turn zero. A negative flag certifies a pure positive tape
in paired mode with high phase. -/
def solve (d : Nat) (r p : Bool) (v : Tokens) : Bool × Nat :=
  if _ : v=[] then (true,0)
  else if _ : ready r p v then (false,0)
  else
    let t := scan d r p p v
    let z := solve d p t.1 t.2
    (z.1,z.2+1)
termination_by rank r p v
decreasing_by exact decrease _ _ _ _ (by assumption) (by assumption)

def classify (d : Nat) (p : Bool) (w : Word) := solve d false p (w.map Bool.toNat)

end Rule30.TrackSpool.Settle
