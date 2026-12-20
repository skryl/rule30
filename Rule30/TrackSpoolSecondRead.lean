import Rule30.TrackSpoolSecondSlots

/-! Four additional pass boundaries on a single ordinary orbit.
Both phase bits are physical. Only these bits choose between
layouts. There is no running parity calculation by the observer. -/
namespace Rule30.TrackSpool.Second
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2000000

def tape (x : Row) (z : Int) (s r n : Nat) (second p q y : Bool) : Nat → Word
  | 0 => []
  | m+1 => sectionAt x z s r n second p q y ++ tape x (lower z r) s r n second p q y m
def project (x : Row) (z : Int) (s r n m : Nat) (second p q y : Bool) : Window.Config :=
  ⟨Weave.slot q,tape x z s r n second p q y m⟩
def read (x : Row) (z : Int) (s r n m : Nat) (second y : Bool) :=
  project x z s r n m second (x (tap z r m false+s)) (x (tap z r m second+s)) y
def extra (second y : Bool) := (if second then 2 else 0)+y.toNat
def date (e : Nat) (second y : Bool) := time (e+extra second y)
def which (d : Nat) (second y : Bool) := 2*d+4+extra second y

variable {x : Row} {z : Int} {s r n d e : Nat} {u : Count} {bs : Word}

theorem content (h : Live x s z u r bs)
    (a : 0<n) (c : n≤8) (t : 768*n≤r) (second p q y : Bool) :
    tape (run x s) z s r n second p q y bs.length=Lanes.text q y
      (if second then flush n p u bs else (Depth.scan n u.p bs).2) := by
  induction bs generalizing z u with
  | nil => cases second <;> cases y <;> rfl
  | cons b bs ih =>
    have w := (Count.parts h.1).1
    rw [List.length_cons,tape,readSection h a c t,ih (pass h).1]
    cases second
    · simp only [Bool.false_eq_true,↓reduceIte,Depth.scan,Count.toggle w,Lanes.text_append]
    simp only [↓reduceIte,flush,Lanes.text_append]

theorem config (h : Live x s z .none r bs) (ne : bs≠[])
    (a : 0<n) (c : n≤8) (t : 768*n≤r) (second y : Bool) :
    read (run x s) z s r n bs.length second y=
      (⟨Weave.slot (cursor (Count.finish .none bs) second),
        Lanes.text (cursor (Count.finish .none bs) second) y
          (if second then flush n (Count.finish .none bs).p .none bs
            else (Depth.scan n true bs).2)⟩ : Window.Config) := by
  have g (v : Bool) : run x s (tap z r bs.length v+s)=cursor (Count.finish .none bs) v :=
    last h ne (by omega) v
  rw [read,g,g,project,content h a c t]
  rfl

theorem epoch (d : Nat) (h : Count.fits .none bs) (v y : Bool) :
    Code.epoch (Depth.source d bs) (which d v y)=
      (⟨Weave.slot (cursor (Count.finish .none bs) v),
        Lanes.text (cursor (Count.finish .none bs) v) y
          (if v then flush (Depth.maximum d) (Count.finish .none bs).p .none bs
            else (Depth.scan (Depth.maximum d) true bs).2)⟩ : Window.Config) := by
  have p : (Depth.scan (Depth.maximum d) true bs).1=(Count.finish .none bs).p :=
    Count.cursor _ h
  cases v <;> cases y
  · rw [which,show extra false false=0 from rfl,Nat.add_zero,Depth.beyond,Weave.start,p]
    rfl
  · rw [which,show extra false true=1 from rfl,Code.epoch,Depth.beyond,Weave.first,p]
    rfl
  · rw [show which d true false=2*d+6 by unfold which extra;simp,second d h]
    rfl
  rw [show which d true true=2*d+6+1 by unfold which extra;simp,Code.epoch,second d h,
    Weave.first]
  rfl

theorem cap (l : d≤1) : Depth.maximum d≤8 := by
  rcases show d=0 ∨ d=1 by omega with rfl|rfl <;> decide

theorem exactRow (h : Live x s z .none r bs) (ne : bs≠[]) (l : d≤1)
    (t : 768*Depth.maximum d≤r) (second y : Bool) :
    read (run x s) z s r (Depth.maximum d) bs.length second y=
      Code.epoch (Depth.source d bs) (which d second y) := by
  rw [config h ne (show 0<Depth.maximum d from Nat.two_pow_pos _) (cap l) t,epoch d h.1]

theorem four (z : Int) (ne : bs≠[]) (h : Count.fits .none bs) (l : d≤1)
    (t : 768*Depth.maximum d≤r) (a : span r*bs.length≤e) (second y : Bool) :
    let s := date e second y
    read (run (load z r bs) s) (top z r) s r (Depth.maximum d) bs.length second y=
      iterateSource CTS.next (Depth.source d bs)
        (Code.elapsed (Depth.source d bs) (which d second y)) := by
  dsimp only
  rw [Code.source]
  exact exactRow (ordinary h (show span r*bs.length≤e+extra second y by omega) z) ne l t _ _

theorem alarmBit (z : Int) (ne : bs≠[]) (h : Count.fits .none bs) (pos : 0<r)
    (a : span r*bs.length≤e) (d : Nat) :
    run (load z r bs) (time e) (tap (top z r) r bs.length true+↑(time e))=false ↔
    Halts CTS.next CTS.halted (Depth.source d bs) :=
  decisive (ordinary h a z) ne pos

theorem increasing (e : Nat) :
    date e false false<date e false true ∧ date e false true<date e true false ∧
    date e true false<date e true true := by
  have h (i : Nat) : time i<time (i+1) := by
    have a := Nat.two_pow_pos i
    unfold time;rw [Nat.pow_succ];omega
  exact ⟨h e,h (e+1),h (e+2)⟩

end Rule30.TrackSpool.Second
