import Rule30.TrackSpoolRewrite

/-! The exact first transition beyond the depth guarantee. In arrival
order, singleton blocks flip a one-bit carry. Each live block needs
that incoming carry. Independent local outputs cannot recover this
pass on all mixed inputs, even with a length-dependent block width. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def writes (n : Nat) (p b : Bool) : Word :=
  if b then (if p then letters (n*2) else Choice.zeros n)
  else (if p then [] else [false])

def scan (n : Nat) (p : Bool) : Word → Weave.State
  | [] => (p,[])
  | b::bs =>
    let u := scan n (if b then p else !p) bs
    (u.1,writes n p b ++ u.2)

theorem coldLast (d : Nat) : cold d (d+1)=1 := by rw [cold,Nat.sub_self]

theorem lastBlock (d : Nat) (b p : Bool) :
    machine.walk true p (piece d (d+1) b)=
      (if b then p else !p,writes (maximum d) p b) := by
  rw [piece,coldLast]
  cases b
  · cases p <;> rfl
  cases p
  · exact Choice.lower _
  exact active _

theorem lastWalk (d : Nat) (p : Bool) (bs : Word) :
    machine.walk true p (word d (d+1) bs)=scan (maximum d) p bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [word,List.flatMap_cons,Weave.Machine.append,lastBlock]
    dsimp only
    rw [←word,ih,scan]

theorem beyond (d : Nat) (bs : Word) :
    Code.epoch (source d bs) (2*d+4)=Weave.start table (scan (maximum d) true bs) := by
  rw [show 2*d+4=2*(d+1)+1+1 by omega,Code.epoch,Code.epoch,
    turn d (d+1) (Nat.le_refl _),Weave.first,Weave.second]
  change Weave.start table (Weave.turn machine.compile (true,word d (d+1) bs))=_
  rw [Weave.Machine.exactly,Weave.Machine.turn,lastWalk]

theorem carry (n : Nat) (p : Bool) (bs : Word) :
    (scan n p bs).1=(p ^^ decide (bs.count false%2=1)) := by
  induction bs generalizing p with
  | nil => simp [scan]
  | cons b bs ih =>
    cases b
    · rw [scan]
      dsimp only
      rw [ih,List.count_cons_self]
      have e : decide ((bs.count false+1)%2=1)=(!decide (bs.count false%2=1)) := by
        by_cases v : bs.count false%2=1
        · rw [decide_eq_true v,decide_eq_false (by omega)];rfl
        rw [decide_eq_false v,decide_eq_true (by omega)];rfl
      rw [e]
      cases p <;> cases decide (bs.count false%2=1) <;> rfl
    simp [scan,ih]

theorem noSeparate (n : Nat) (h : 0<n) :
    ¬∃ f : Bool → Word,∀ bs,(scan n true bs).2=bs.flatMap f := by
  rintro ⟨f,a⟩
  have r := a [false]
  have s := a [true]
  have t := a [false,true]
  simp only [scan,writes,Bool.false_eq_true,↓reduceIte,Bool.not_true,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] at r s t
  rw [←r,←s,List.nil_append] at t
  have g := congrArg List.length t
  rw [Choice.zeros,List.length_replicate,letters,TrackSpool.width,show pair.length=2 from rfl] at g
  omega

theorem noLocalLengths (n : Nat) :
    ¬∃ f g : Bool → Nat,∀ a b,((scan n true [a,b]).2).length=f a+g b := by
  rintro ⟨f,g,h⟩
  have a := h false false
  have b := h false true
  have c := h true false
  have d := h true true
  simp only [scan,writes,Bool.false_eq_true,↓reduceIte,Bool.not_true,
    List.length_append,List.length_nil,List.length_cons,Choice.zeros,List.length_replicate,
    letters,TrackSpool.width,show pair.length=2 from rfl] at a b c d
  omega

end Rule30.TrackSpool.Depth
