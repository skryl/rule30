import Rule30.QuickStopShelfInput

/-! Two calibrated moving readers. The outer clock lives
on the full, unmodified input. The inner clock is defined
on the row truncated just before the list of pairs. Its
comparisons on the true row are transferred by locality. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

variable (s : Tape)

theorem returns (h : Head) : walk (word h) 1>>>36=word h>>>36 := by
  cases h with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

def inner := Port.Queue.mount (initTemplate s.h) (upper s.h) (by decide)
  36 0 (Binary.age 0 (tape s)) (returns s.h)
def outerClock := Port.Queue.mount (ready s) (outer s) (by unfold endAt;omega)
  0 0 (Binary.age 0 (tape s)) (by decide)

def readers (x : Row) (r : Int) : Clock × Clock :=
  let w := read x (r-4096).toNat
  (inner w,outerClock w)

theorem setup (r : Int) (e : Flare.Prefix.End (start s) r) :
    let (c,q) := readers (start s) r
    c.x=template s.h ∧ q.x=start s ∧ c.d=90 ∧ q.d=r ∧
    c.P=1 ∧ q.P=1 ∧ c.E=q.E ∧ q.E=Binary.age 0 (tape s) := by
  rw [readers,decoded s r e]
  exact ⟨rfl,rfl,rfl,(Int.add_zero (endAt s)).trans ((endRow s).unique e),rfl,rfl,rfl,rfl⟩

private theorem literalRule {c : Clock} (h : c.x c.d=true) (g : c.x (c.d+1)=false) :
    Binary.Loaded c program := by
  change [c.x (c.d+↑(0:Nat)),c.x (c.d+↑(1:Nat))]=[true,false]
  rw [Int.natCast_zero,Int.add_zero,Int.natCast_one,h,g]

theorem loaded : Binary.Loaded (outerClock s) program := by
  have e : (outerClock s).d=endAt s := Int.add_zero _
  apply literalRule
  · rw [show (outerClock s).x=start s from rfl,e,(endRow s).1]
  rw [show (outerClock s).x=start s from rfl,e]
  exact (endRow s).2 (endAt s+1) (by omega)

theorem loadedInner : Binary.Loaded (inner s) program :=
  literalRule (right s.h).1 ((right s.h).2 91 (by decide))

theorem taps (k : Nat) (l : k<5) : (inner s).tap (k+1)=54+↑(Pairs.shift k) := by
  apply (inner s).locate ((upper s.h).higher (Pairs.shift k)) _
  rw [show (inner s).P=1 from rfl]
  have h : ∀ j : Fin 5,walk (word s.h>>>Pairs.shift j.val) (1*2^(j.val+1))=
      (word s.h>>>Pairs.shift j.val) ^^^ 1 := by
    cases s.h with
    | mk a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  exact h ⟨k,l⟩

theorem actual (n : Nat) : (outerClock s).row n=frame (start s) n := by
  rw [Clock.row,show (outerClock s).P=1 from rfl,Nat.one_mul];rfl

theorem close (n : Nat) (l : 91+2*n<4096) (i : Int) (g : i≤91) :
    frame (start s) n i=(inner s).row n i := by
  rw [Clock.row,show (inner s).P=1 from rfl,Nat.one_mul]
  apply light_cone
  intro j _ h
  exact same _ (by omega)

theorem header (n : Nat) (l : 91+2*n<4096) :
    Binary.table (inner s) 2 (frame (start s) n)=[true,false] ∧
    Binary.table (outerClock s) 2 (frame (start s) n)=[true,false] := by
  constructor
  · refine Eq.trans ?_ (show Binary.table (inner s) 2 ((inner s).row n)=[true,false]
      from Binary.read _ (loadedInner s) n)
    unfold Binary.table
    congr 1
    funext i
    apply close _ _ l
    rw [show (inner s).d=90 from rfl];omega
  rw [←actual]
  exact Binary.read _ (loaded s) n

theorem transfer {c : Clock} {x y : Row} (h : ∀ i≤c.d,x i=y i) (j : Nat) (w : Word) :
    Binary.parse c 2 x j w=true ↔ Binary.parse c 2 y j w=true := by
  rw [Binary.parse,Binary.parse,Clock.check,Clock.check,c.band,c.band]
  exact ⟨fun p i a b => (h i b).symm.trans (p i a b),fun p i a b => (h i b).trans (p i a b)⟩

theorem earlyBound {i : Nat} (g : i≤stop s) : stamp s i≤45 := by
  have v := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans g (bound s))
  rw [early s g]
  omega

theorem parse (i : Nat) (h : i≤stop s) (j : Nat) (w : Word) :
    let x := frame (start s) (stamp s i)
    (Binary.parse (inner s) 2 x j w=true ↔ i=j ∧ w=(current s i).tape) ∧
    (Binary.parse (outerClock s) 2 x j w=true ↔ i=j ∧ w=(current s i).tape) := by
  have u := liveTo s (.inl h)
  have g (c : Clock) (e : c.E=Binary.age 0 (tape s)) :
      Binary.parse c 2 (c.row (stamp s i)) j w=true ↔ i=j ∧ w=(current s i).tape := by
    obtain ⟨_,a,b⟩ := Binary.reaches e u
    exact Binary.parsed _ a b j w
  have l := earlyBound s h
  constructor
  · refine (transfer (c:=inner s) ?_ j w).trans (g _ rfl)
    intro r v
    rw [show (inner s).d=90 from rfl] at v
    exact close s _ (by omega) r (by omega)
  dsimp only
  rw [←actual]
  exact g _ rfl

theorem mark (i : Nat) (h : i≤stop s) :
    let x := frame (start s) (stamp s i)
    (Binary.Mark (inner s) [0,2] 0 x ↔ target.marked (current s i)) ∧
    (Binary.Mark (outerClock s) [0,2] 0 x ↔ target.marked (current s i)) := by
  have v : Binary.Mark (outerClock s) [0,2] 0 (frame (start s) (stamp s i)) ↔
      target.marked (current s i) := by
    rw [←actual]
    exact (Binary.marked _ (p:=target) (Binary.reaches (c:=outerClock s) rfl (liveTo s (.inl h))
      |>.elim fun a b => ⟨i,a,b⟩)).symm
  refine ⟨Iff.trans ?_ v,v⟩
  unfold Binary.Mark
  exact exists_congr fun j => exists_congr fun w => and_congr_right fun _ =>
    (parse s i h j _).1.trans (parse s i h j _).2.symm

end Rule30.Quick.Stop.Free.Port.Shelf
