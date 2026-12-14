import Rule30.TransitRouterClock

/-!
A finite window distinguishes the two program bits at every tick.
Reading the bits in order supplies the positions of all the later
windows, so one decoder works for all programs of a given length.
-/
namespace Rule30.Transit.Router
open Ruler Panel
open HeadContact (Train)

def Blank (x : Row) := ∀ k>0, x k=false

theorem Blank.time {x : Row} (h : Blank x) (t : Nat) : Blank (frame x t) := by
  induction t with
  | zero => rw [origin];exact h
  | succ t ih =>
    intro k l
    rw [update,ih _ l,ih _ (by omega),ih _ (by omega)]
    rfl

def root : Base where
  e := Junction.train HeadContact.single 1
  z := 0
  clock := rfl

namespace Base
variable {s : Base} {x : Row}

theorem nonpos (a : Blank s.e.seed) : s.e.site≤0 := by
  apply Int.le_of_not_gt
  intro h
  have q := a _ h
  rw [s.e.start.1] at q
  contradiction

theorem tail (a : Blank s.e.seed) (b : Bool) : Blank (s.child b).e.seed := by
  intro k l
  have h := (s.live b 0).suffix
  rw [origin] at h
  exact (h k (by have := nonpos a;omega)).trans (a.time _ _ l)

theorem clear (a : Blank s.e.seed) (bs : List Bool) : Blank (s.descend bs).e.seed := by
  induction bs generalizing s with
  | nil => exact a
  | cons b bs ih => exact ih (tail a b)

theorem finite (a : Blank s.e.seed) (t : Nat) (j : Int)
    (out : j<s.e.site-2*↑t ∨ 0<j) : frame s.e.seed t j=false := by
  rcases out with l|u
  · rw [frame]
    exact (s.e.start.after _).2 _ (by omega)
  exact a.time t _ u

def Window (s : Base) (x : Row) (b : Bool) (t : Nat) :=
  ∀ k : Fin (1-s.q).toNat,
    x (-↑k.val)=frame (s.child b).e.seed t (-↑k.val)

instance (s : Base) (x : Row) (b : Bool) (t : Nat) :
    Decidable (s.Window x b t) := by unfold Window;infer_instance

variable {b : Bool} {t : Nat}

theorem Window.live (a : Blank s.e.seed) (w : Blank x) (h : s.Window x b t) :
    s.Live b x t := by
  intro k l
  by_cases u : k≤0
  · have v := h ⟨(-k).toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg (show 0≤ -k by omega),Int.neg_neg] using v
  have q : 0<k := by omega
  exact (w _ q).trans ((tail a b).time t _ q).symm

theorem Live.window (h : s.Live b x t) : s.Window x b t :=
  fun _ => h _ (by omega)

theorem Live.blank (h : s.Live b x t) (a : Blank s.e.seed) : Blank x :=
  fun k l => (h.suffix _ (by have := nonpos a;omega)).trans (a.time _ _ l)

theorem Live.residue (h : s.Live b x t) : s.Live b x (t%(2*s.p)) := by
  have m := (s.child b).e.reset (t/(2*s.p))
  have z : Matches (frame (s.child b).e.seed (2*s.p*(t/(2*s.p))))
      (s.child b).e.seed (s.q-1) :=
    fun k l => m k (by rw [child_site];omega)
  have q := z.time (t%(2*s.p))
  rw [← add,Nat.div_add_mod] at q
  exact Matches.join h q

def test (s : Base) (x : Row) :=
  !(decide (∀ n : Fin (2*s.p), ¬s.Window x true n.val))

theorem Live.tested (h : s.Live b x t) (a : Blank s.e.seed) : s.test x=b := by
  unfold test
  cases b
  · have q : ∀ n : Fin (2*s.p), ¬s.Window x true n.val := by
      intro n u
      have v := (h.same (u.live a (h.blank a))).1
      contradiction
    rw [decide_eq_true q];rfl
  have q : ¬∀ n : Fin (2*s.p), ¬s.Window x true n.val :=
    fun v => v ⟨t%(2*s.p),Nat.mod_lt _ (Nat.mul_pos (by decide) s.positive)⟩ h.residue.window
  rw [decide_eq_false q];rfl

def decodeBits : Base → Row → Nat → List Bool
  | _,_,0 => []
  | s,x,n+1 =>
    let b := s.test x
    b :: decodeBits (s.child b) x n

theorem program (a : Blank s.e.seed) (bs : List Bool) (t : Nat) :
    s.decodeBits (frame (s.descend bs).e.seed t) bs.length=bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have v : s.Live b (frame (s.descend (b::bs)).e.seed t) ((s.child b).lag bs+t) :=
      s.stage_live [] b bs t
    rw [List.length_cons,decodeBits,v.tested a,descend,ih (tail a b)]

end Base

theorem root_blank : Blank root.e.seed := by
  intro k l
  change Counter.one k=false
  simp [Counter.one,show k≠0 by omega]

end Rule30.Transit.Router
