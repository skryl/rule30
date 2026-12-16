import Rule30.MarchLogTape

namespace Rule30.MovingReel.March.Log
open Drive (Command)
open Echo (Agree cell route)
open Sand (Difference)
open ForwardLoom.Braid (view)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {x y p q : Row} {a b d : Bool} {m n i j k t : Nat}

/-! An external streaming inverse. This proof uses n literal samples,
in order, from a single ordinary Rule 30 row. The reference predictions
are mathematical functions of the previous answers. No intervention. -/
variable {h g : Tape}

def read (a b : Bool) (n t : Nat) (z : Tape) : Nat → Tape
  | 0 => fun _=>false
  | k+1 =>
    let u := read a b n t z k
    fun i=>if i=k then u k ^^ (record a b n t u k ^^ z k) else u i

theorem recover (a b : Bool) (n t : Nat) (h : Tape) (l : k≤n) :
    ∀i<k, read a b n t (record a b n t h) k i=h i := by
  induction k with
  | zero => intro i g;omega
  | succ k ih =>
    have e := ih (by omega)
    intro i v
    rw [read]
    by_cases u : i=k
    · subst i
      simp only [if_true]
      have f := atIndex (show k<n by omega) a b t e
      exact (by decide : ∀u x y b : Bool,(x=y ↔ u=b) → (u ^^ (x ^^ y))=b) _ _ _ _ f
    simp only [if_neg u]
    exact e i (by omega)

theorem identify (a b : Bool) (n t : Nat) (l : k≤n) :
    (∀i<k,record a b n t h i=record a b n t g i) ↔ ∀i<k,h i=g i := by
  constructor
  · intro d
    induction k with
    | zero => intro i g;omega
    | succ k ih =>
      have v := ih (by omega) (fun i e=>d i (by omega))
      intro i e
      exact (atIndex (show i<n by omega) a b t (h:=h) (g:=g)
        (fun j r=>v j (by omega))).mp (d i e)
  intro d i v
  exact (atIndex (show i<n by omega) a b t (h:=h) (g:=g)
    (fun j r=>d j (by omega))).mpr (d i v)

theorem clock (s : Tape) (n : Nat) :
    Toggle.elapsed (plan s) n=52+748*n ∧ Toggle.shift (plan s) n=26+343*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Toggle.elapsed,Toggle.shift,ih.1,ih.2]
    simp [plan,Toggle.time,Toggle.distance];omega

def offset (k i : Nat) : Int := 1091*((k:Int)-i)-40

theorem place (a b : Bool) (n k i : Nat) (h : Tape) :
    Toggle.frame (machine a b h n) (plan (encode a h)) k (offset k i)=
      record a b n (52+748*k) h i := by
  have c := clock (encode a h) k
  rw [Toggle.frame,view,c.1,c.2,record]
  congr 1;unfold offset pos;omega

theorem archive (a b : Bool) (n k : Nat) (l : k≤n) :
    (∀i<k,Toggle.frame (machine a b h n) (plan (encode a h)) k (offset k i)=
      Toggle.frame (machine a b g n) (plan (encode a g)) k (offset k i)) ↔
    (∀i<k,Toggle.arm (plan (encode a h)) i (machine a b h n)=
      Toggle.arm (plan (encode a g)) i (machine a b g n)) := by
  simp only [place,identify a b n _ l]
  exact forall_congr' fun i=>forall_congr' fun e=>by
    rw [physical a b h (show i<n by omega),physical a b g (show i<n by omega)]

end Rule30.MovingReel.March.Log
