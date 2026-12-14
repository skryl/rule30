import Rule30.QuickLibraryBraidReplay
import Rule30.Front

/-!
The first ray below a restored portion that really changes. Its
existence follows from the difference between a live address and
a nominal block on the main westward scan. At every phase it flips
on the next visit while all higher rays return exactly.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet

def moving (x : Row) (t : Nat) : Row := fun i => run x t (i+↑t)

variable {x y : Row} {a : Bool} {s : Tape} {j r : Int} {n p k : Nat}

@[simp] theorem moving_zero (x : Row) : moving x 0=x := by
  funext i
  simp [moving,run]

theorem moving_add (x : Row) (t u : Nat) :
    moving x (t+u)=moving (moving x t) u := by
  have e : moving x t = Carrier.here (run x t) ↑t := by
    funext i
    rw [moving,Carrier.here,Int.add_comm]
  funext i
  rw [e,moving,moving,run_add,Carrier.translated,Carrier.here,
    show ↑t+(i+↑u)=i+↑(t+u:Nat) by omega]

theorem moving_step (x : Row) (t : Nat) (r : Int) :
    moving x (t+1) r =
      (moving x t r ^^ (moving x t (r+1) || moving x t (r+2))) := by
  rw [moving_add]
  change localRule (moving x t (r+1-1)) (moving x t (r+1)) (moving x t (r+1+1))=_
  rw [Int.add_sub_cancel,show r+1+1=r+2 by omega]
  rfl

theorem moves (h : Live (run x p) (j+↑p) a s n) :
    Live (moving x p) j a s n := by
  constructor
  · intro i hi
    rw [moving,show j+↑i+↑p=j+↑p+↑i by omega]
    exact h.address i hi
  apply h.strip.copy
  intro i _ _
  rw [moving]
  congr 1
  omega

theorem stage (a : Bool) (s : Tape) (k n : Nat) :
    Live (moving (row a s) (time k)) (-274*↑k) (control a s k) (skip s k) n := by
  have h := ((loaded a s (k+n)).scan (k:=k) (by omega)).1
  rw [show reader 0 k= -274*↑k+↑(time k) by unfold reader time;omega,
    show k+n-k=n by omega] at h
  exact moves h

theorem signal (a : Bool) (s : Tape) (k : Nat) (pos : 0<k) :
    moving (row a s) 11 (-274*↑k+1)=true ∧
      moving (row a s) (192*k+11) (-274*↑k+1)=false := by
  have u := (stage a s 0 k).strip (k-1) (by omega)
  rw [show foot (-274*↑(0:Nat)) (k-1+1)= -274*↑k by unfold foot;omega] at u
  have v := (stage a s k 0).address 1 (by decide)
  constructor
  · exact ((boundary u) 1 (by decide)).symm.trans (by decide +kernel)
  rw [show 192*k+11=time k by unfold time;omega]
  exact v.symm.trans (by rw [tag_bits,if_neg (by decide)];decide +kernel)

def Flip (x : Row) (p : Nat) (r : Int) := Rightmost x (moving x p) r

theorem Flip.later (h : Flip x p r) (t : Nat) :
    Rightmost (moving x t) (moving x (p+t)) r := by
  rw [moving_add]
  have u := Rightmost.after h t
  exact ⟨u.1,fun i hi => u.2 (i+(↑t:Int)) (by omega)⟩

theorem Flip.inverts (h : Flip x p r) (t : Nat) :
    moving x (p+t) r=(!moving x t r) := by
  have e := (h.later t).1
  cases u : moving x t r <;> cases v : moving x (p+t) r <;> simp [u,v] at e ⊢

theorem Flip.returns (h : Flip x p r) (t m : Nat) (i : Int) (gt : r<i) :
    moving x (m*p+t) i=moving x t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m+1)*p+t=p+(m*p+t) by rw [Nat.succ_mul];omega]
    exact ((h.later _).2 i gt).symm.trans ih

theorem changes (a : Bool) (s : Tape) (n : Nat) :
    ∃ r : Int, -274*↑(2^(32+274*n):Nat)+1≤r ∧ r< -274*↑n ∧
      Flip (row a s) (interval n) r := by
  let q := 2^(32+274*n)
  let x := row a s
  have e := signal a s q (Nat.two_pow_pos _)
  have diff : x≠moving x (interval n) := by
    intro g
    have v : moving x (interval n+11) (-274*↑q+1)=false := e.2
    rw [moving_add,←g] at v
    exact Bool.noConfusion (v.symm.trans e.1)
  have upper (i : Int) (hi : -274*↑n≤i) : x i=moving x (interval n) i := by
    have u := (closed a s).restore n 1 i (by unfold foot;omega)
    rw [visit,Nat.one_mul] at u
    exact u.symm
  obtain ⟨r,h⟩ := exists_rightmost (r:= -274*↑n) diff (fun i hi => upper i (by omega))
  have f : Flip x (interval n) r := h
  refine ⟨r,?_,?_,f⟩
  · apply Int.le_of_not_gt
    intro b
    have a := (f.later 11).2 _ b
    exact Bool.noConfusion (e.1.symm.trans (a.trans e.2))
  exact Int.lt_of_not_ge (fun b => h.1 (upper _ b))

end Rule30.Quick.Seven.Library.Braid
