import Rule30.DoubleRelayBobbinTrackPostFlashTwin
import Rule30.DoubleRelayBobbinTrackPostFlashAgeRead

/-! The very column with the first double zero carries the data ten
ticks later. No clock residue is necessary at startup. The two state
bits at a stop are the current parity and the last sampled payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def parity (m : Nat) := decide (m%2=1)

theorem parity_add (n m : Nat) : parity (n+m)=xor (parity n) (parity m) := by
  unfold parity
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;>
    rcases (show m%2=0 ∨ m%2=1 by omega) with k|k <;> simp [Nat.add_mod,h,k]

def date (n : Nat) := 27+26*n

variable {x : Row} {a : Int} {n m t j : Nat}

theorem Ready.travel (h : Ready x a) (m : Nat) :
    Cut.PulseAt (run x (37+26*m)) (a-13-13*↑m) (xor (!x (a+12)) (parity m)) := by
  rw [run_add]
  exact h.emit.flight m

theorem Ready.carry (h : Ready x a) (m : Nat) :
    run x (37+26*m) (a-7-13*↑m)=xor (x (a+12)) (parity m) := by
  have g := h.travel m
  have z := Center.word_bit (run x (37+26*m)) (a-13-13*↑m) (show 6<10 by decide)
  rw [g.2,show a-13-13*↑m+↑(6:Nat)=a-7-13*↑m by omega] at z
  rw [←z]
  cases x (a+12) <;> cases parity m <;> decide

theorem Ready.wave (h : Ready x (site n)) : Age.Wave x (date n) := by
  apply Age.wave h.armed
  rw [show date n+2=29+26*n by unfold date; omega]
  exact h.first

theorem Ready.payload (h : Ready x (site n)) (m : Nat) :
    run x (date n+26*m+10) (Age.place m)=xor (x (site n+12)) (parity (n+m)) := by
  rw [show date n+26*m+10=37+26*(n+m) by unfold date; omega,
      show Age.place m=site n-7-13*↑(n+m:Nat) by unfold Age.place site; omega]
  exact h.carry _

/-- Same arrival for either input. All three observations are at
the same site. Every station works independently. -/
theorem Ready.packet (h : Ready x (site n)) (m : Nat) :
    Age.low x m (date n+26*m) ∧ (∀i<date n+26*m,¬Age.low x m i) ∧
    xor (run x (date n+26*m+10) (Age.place m)) (parity (n+m))=x (site n+12) := by
  refine ⟨(h.wave m).1,(h.wave m).2,?_⟩
  rw [h.payload]
  cases x (site n+12) <;> cases parity (n+m) <;> rfl

abbrev State := Bool × Bool

def update (z : State) (u v b : Bool) : State :=
  (!z.1,if u || v then z.2 else xor b z.1)

def read (s : Nat → Bool) (p r : Bool) : Nat → State
  | 0 => (p,r)
  | k+1 => update (read s p r k) (s (25*k)) (s (25*k+1)) (s (25*k+10))

theorem index (s : Nat → Bool) (r : Bool) (n m : Nat) :
    (read s (parity n) r m).1=parity (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [read,update,ih,←Nat.add_assoc,parity_add (n+m) 1]
    cases parity (n+m) <;> rfl

def Reader (x : Row) (t : Nat) (p r : Bool) (k : Nat) :=
  (read (Age.path x t) p r k).2

theorem Ready.write (h : Ready x (site n)) (q : t=date n+m) (r : Bool) :
    Reader x t (parity n) r (m+1)=x (site n+12) := by
  have e := (h.wave.unique.mpr q).1
  rw [Reader,read,update,e.1,e.2,index]
  have b : Age.path x t (25*m+10)=run x (date n+26*m+10) (Age.place m) := by
    rw [Age.path,show t+(25*m+10)=date n+26*m+10 by omega,
        show Age.head (25*m+10)=Age.place m by unfold Age.head Age.place; omega]
  rw [b]
  exact (h.packet m).2.2

theorem Ready.stable (h : Ready x (site n)) (q : date n≤t) (r : Bool) (l : t-date n<j) :
    Reader x t (parity n) r j=x (site n+12) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases f : j=t-date n
    · exact h.write (by omega) r
    have u := h.wave.before (t:=t) (m:=j) (by omega)
    have z : (Age.path x t (25*j) || Age.path x t (25*j+1))=true := by
      unfold Age.hit at u
      cases a : Age.path x t (25*j) <;> cases b : Age.path x t (25*j+1) <;> simp_all
    rw [Reader,read,update,z]
    exact ih (by omega)

theorem Ready.woken (h : Ready x (site n)) (g : Age.awake x t) (r : Bool) (l : t-date n<j) :
    Reader x t (parity n) r j=x (site n+12) := by
  have e := start h.armed (show Rotor.Front.Pair.Compass.Queue.Flare.first x (date n+1+1) by
    rw [show date n+1+1=29+26*n by unfold date; omega]; exact h.first)
  have a : date n+1≤t :=
    Nat.le_of_not_gt fun q => Bool.false_ne_true ((e.2 _ q).symm.trans g)
  exact h.stable (by omega) r l

theorem Ready.restart (h : Ready x (site n)) (cut : Nat) :
    (∃t,cut≤t ∧ Age.awake x t) ∧
    ∀t,Age.awake x t → ∀r j,t-date n<j → Reader x t (parity n) r j=x (site n+12) :=
  ⟨(Age.wake h.armed cut).mpr h.first.rings,fun _ g r _ l => h.woken g r l⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
