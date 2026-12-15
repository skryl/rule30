import Rule30.CompassBellApertureSevenSpringRun

namespace Rule30.Watched.Control.Seven.Edge.Spring
open Ripple (keep)
open Twist (Command)

def swap : Command := (true,false)
def unedited : Controls := fun _ => false
def atRound (r : Nat) : Controls := fun n => decide (n=r)
def tap (n : Nat) : Int := -1-150*n
def due (n : Nat) := 560*n+28
def out (s : Row) (n : Nat) := run s (due n) (tap n)

private theorem base (s : Row) (n : Nat) : block s unedited n=run s (560*n) := block_eq _ _

theorem ordinary (g : Command) (b : Bool) (n : Nat) :
    let s := initial g b
    let c := expect g b unedited n
    see (run s (560*n)) (150*n) keep c ∧ out s n=c ∧
      see (run s (560*n+280)) (75+150*n) g c ∧
      run s (560*(n+1)) (3-(150+150*n))=Twist.next g c := by
  have t := observe unedited g b n
  simp only [base,unedited,replace,Bool.false_eq_true,if_false,Bool.xor_false,
    ←run_add] at t
  rw [show 560*n+28+252=560*n+280 by omega,
    show 560*n+28+532=560*(n+1) by omega] at t
  exact t

theorem oscillation (b : Bool) (n : Nat) :
    out (initial swap b) (n+1)= !(out (initial swap b) n) := by
  rw [(ordinary swap b (n+1)).2.1,(ordinary swap b n).2.1,expect]
  cases expect swap b unedited n <;> rfl

private theorem earlier (b : Bool) (s : Row) {n r : Nat} (h : n≤r) :
    block s (atRound r) n=block s unedited n ∧
    expect swap b (atRound r) n=expect swap b unedited n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have f : atRound r n=unedited n := by simp [atRound,unedited,show n≠r by omega]
    rw [block,block,expect,expect,p,q,f]
    exact ⟨rfl,rfl⟩

private theorem later (b : Bool) (s : Row) (r k : Nat) :
    block s (atRound r) (r+1+k)=run (flip (run s (due r)) (tap r)) (532+560*k) ∧
    expect swap b (atRound r) (r+1+k)= !(expect swap b unedited (r+1+k)) := by
  induction k with
  | zero =>
    obtain ⟨p,q⟩ := earlier b s (Nat.le_refl r)
    rw [Nat.add_zero,block,expect,expect,p,q,base,unedited,←run_add,replace,
      if_pos (show atRound r r=true by simp [atRound])]
    exact ⟨rfl,by cases expect swap b unedited r <;> simp [unedited,atRound,Twist.next,swap]⟩
  | succ k ih =>
    have f : atRound r (r+1+k)=false := by simp [atRound,show r+1+k≠r by omega]
    rw [←Nat.add_assoc,block,expect,expect,ih.1,ih.2,replace,f,if_neg (by decide),
      ←run_add,←run_add,show 532+560*k+28+532=532+560*(k+1) by omega]
    exact ⟨rfl,by cases expect swap b unedited (r+1+k) <;> rfl⟩

theorem effect (b : Bool) (r k : Nat) :
    let s := initial swap b
    let n := r+1+k
    let q := flip (run s (due r)) (tap r)
    run q (560*(k+1)) (tap n)= !(out s n) := by
  dsimp only
  have t := (observe (atRound r) swap b (r+1+k)).2.1
  obtain ⟨p,q⟩ := later b (initial swap b) r k
  rw [p,q,←run_add,show 532+560*k+28=560*(k+1) by omega] at t
  rw [(ordinary swap b (r+1+k)).2.1]
  exact t

end Rule30.Watched.Control.Seven.Edge.Spring
