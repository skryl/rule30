import Rule30.TrackForkSource

/-! Exact replay from the live 120-cell window. The same argument
applies after a diagnostic single-site toggle in the measured row. -/
namespace Rule30.TrackFork
open TrackBrake
set_option Elab.async false
set_option maxHeartbeats 1500000

def Window (x : Row) (z : Int) (k u : Nat) :=
  ∀ j : Int,k≤j → j<120 → x (z-80+j)=digit u j

def flip (x : Row) (z i : Int) := x i ^^ decide (i=z)
def toggle (u r : Nat) := u ^^^ 2^(80+r)
def hop (u : Nat) := iterate u 20 % 2^120

variable {x : Row} {z : Int} {k d u h : Nat} {b e q : Bool}

theorem Window.next (g : Window x z k u) :
    Window (run x 20) (z-20) (k+40) (hop u) := by
  intro j l r
  have a := Holds.after (x:=digit u) (n:=120) (u:=u) (fun _ _ => rfl) 20
  rw [hop,←a j (by omega),show z-20-80+j=z-80+j-20 by omega]
  change view x 20 (z-80+j)=_
  exact cone (fun i m v => g i (by omega) (by omega))

theorem Window.observe (g : Window x z k u) (l : k≤80) : pins x z=peek u := by
  have a (i : Int) (m : 0≤i) (v : i<40) : x (z+i)=digit u (80+i) := by
    rw [←g _ (by omega) (by omega)]
    congr 1;omega
  rw [pins,a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega),
    a _ (by omega) (by omega),a _ (by omega) (by omega)]
  rfl

theorem Window.change (g : Window x z k u) (r : Nat) :
    Window (flip x (z+r)) z k (toggle u r) := by
  intro j l v
  rw [flip,g j l v,digit,if_pos (by omega),digit,if_pos (by omega),
    toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  simp only [show z-80+j=z+r ↔ 80+r=j.toNat by omega]

theorem Covers.window (g : Covers x z d h b e q) (l : d<h) :
    Window (run x (stop d)) (z-stop d) 0 (stack b e q) := by
  intro j m r
  have a := ready d b e q j (by omega)
  rw [←a,align,show z-stop d-80+j=z+(j-80)-stop d by omega]
  change view x (stop d) (z+(j-80))=_
  apply cone
  intro i w v
  rw [g _ (by unfold stop clock at *;omega) (by omega),field,if_pos l]

end Rule30.TrackFork
