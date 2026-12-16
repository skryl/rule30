import Rule30.DoubleRelayBobbinTrackPostGlintMeetLaunch

/-! Self-timed arrival from two remote physical bits. The diagnostic
observes the same detector before and after one intermediate flip. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
open Gate (Reports)
set_option Elab.async false

def movie (x : Row) (T p : Nat) (u : Bool) (t : Nat) :=
  if t<T then run x t else run (set (run x T) p u) (t-T)

def test (x : Row) (T p : Nat) (u : Bool) (t : Nat) :=
  !valid (sample (movie x T p u t))

def flip (x : Row) (T p : Nat) := test x T p (!(run x T p))

theorem actual (x : Row) (T p : Nat) : test x T p (run x T p)=alarm x := by
  have e : set (run x T) p (run x T p)=run x T := by
    funext j
    unfold set
    split
    · rename_i h
      rw [h]
    rfl
  funext t
  unfold test movie
  split
  · rfl
  rw [e,←run_add,show T+(t-T)=t by omega]
  rfl

theorem later (x : Row) (T p : Nat) (u : Bool) (t : Nat) :
    test x T p u (T+t)=alarm (set (run x T) p u) t := by
  rw [test,movie,if_neg (by omega),show T+t-T=t by omega]
  rfl

variable {T p : Nat}

theorem route (h : Layout T p) (a b u : Bool) :
    Reports (test (seed T p a b) T p u) (T+due p u) := by
  have z := h.wide
  have w := h.long
  have bnd : u.toNat≤1 := by cases u <;> decide
  have c := contact (arrives h a b) h.place (by omega) u
  constructor
  · intro t l
    by_cases e : t<T
    · rw [test,movie,if_pos e]
      exact start T p a b h.wide t (by omega)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [later]
    by_cases g : 8*u.toNat≤v
    · exact early c g (by omega)
    rw [alarm,select (y:=tide v)
      (fun j bnd => untouched (arrives h a b) u v j (by omega)),waiting]
    rfl
  · rw [later,hit c]
  intro r l
  obtain ⟨t,a₀,b₀,y⟩ := again c (r:=r-T) (by omega)
  exact ⟨T+t,by omega,by omega,by rw [later,y]⟩

/-- Input-independent stock, no edits on the first run, and a
diagnostic at exactly the cell where the AND is generated. -/
theorem diagnose (h : Layout T p) (a b : Bool) :
    Reports (alarm (seed T p a b)) (T+due p (a && b)) ∧
    Reports (flip (seed T p a b) T p) (T+due p (!(a && b))) := by
  rw [←actual (seed T p a b) T p,flip,live p a b h.long h.even]
  exact ⟨route h a b _,route h a b _⟩

/-- For these input placements testing the completion date for
the short flight gives the actual NAND. Later reports recur in
every case. -/
theorem nand (h : Layout T p) (a b : Bool) :
    alarm (seed T p a b) (T+(p-9))= !(a && b) := by
  have m := (diagnose h a b).1
  cases e : (a && b) <;> rw [e,due] at m
  · exact m.first
  exact m.before _ (by simp)

def point (T m : Nat) := 28*(T+1+m)

theorem family (k m : Nat) : Layout (4+2*k) (point (4+2*k) m) := by
  unfold point
  constructor <;> omega

theorem permanent (h : Layout T p) (a b : Bool) (r : Nat) :
    ∃t,r≤t ∧ alarm (seed T p a b) t=true :=
  (diagnose h a b).1.restart r

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet
