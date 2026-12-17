import Rule30.LampRelayAlarm
import Rule30.QuickLifetimeMemory

/-!
Only the two raw cells vary with the operands. The right-hand archive
retains both operands and every letter of a terminated suffix at all
ordinary ticks, including startup. This is an injectivity statement,
not an assertion that the alarm inspects the entire archive.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (positive time saved)
open Seven.Life (End)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

def first (n : Nat) (g : Fin 16) : Int := ↑(Seven.Jump.first n)-↑(station (positive g))
def second (n : Nat) (g : Fin 16) : Int := ↑(Seven.Jump.second n)-↑(station (positive g))
def tailStart (n : Nat) (g : Fin 16) : Int := ↑(time n)+26-↑(station (positive g))

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem remote : 921+15*(n:Int)≤first n g ∧ first n g+2=second n g ∧
    second n g<tailStart n g := by
  have k := limits (positive g)
  unfold first second tailStart Seven.Jump.first Seven.Jump.second time
  omega

private theorem same (i : Int) (l : 0<i) :
    initial n g a b u i=Seven.Jump.initial n g a b u i := by
  rw [initial,Seven.Jump.initial,Decade.packed,Decade.packed,
    if_neg (by omega),if_neg (by omega)]
  rfl

theorem raw (i : Int) : input n g a b u i=
    if i=first n g then a else if i=second n g then b else input n g false false u i := by
  rw [input,input,view,view]
  by_cases l : 0<↑(station (positive g))+i
  · rw [same _ _ _ _ _ _ l,same _ _ false false _ _ l,Seven.Jump.raw n g a b]
    simp only [
      show ↑(station (positive g))+i=↑(Seven.Jump.first n) ↔ i=first n g by unfold first;omega,
      show ↑(station (positive g))+i=↑(Seven.Jump.second n) ↔ i=second n g by unfold second;omega]
  have k := remote n g
  rw [if_neg (by omega),if_neg (by omega),initial,initial,Decade.packed,Decade.packed,
    if_pos (by omega),if_pos (by omega)]

theorem after (i : Nat) : input n g a b u (tailStart n g+↑i)=u.testBit i := by
  rw [input,view,tailStart,
    show (↑(station (positive g)):Int)+(↑(time n)+26-↑(station (positive g))+↑i)=
      ↑(time n)+26+↑i by omega,same _ _ _ _ _ _ (by omega),Seven.Jump.after]

variable (w : List Bool)

theorem extent (t : Nat) : End (run (input n g a b (saved w)) t)
    (tailStart n g+↑w.length+↑t) := by
  apply End.forward
  constructor
  · rw [after];exact (Watched.terminated w).1
  intro i l
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=tailStart n g+↑j := ⟨(i-tailStart n g).toNat,by omega⟩
  rw [after]
  exact (Watched.terminated w).2 _ (by omega)

theorem recover {c d : Bool} {v : List Bool} (t : Nat)
    (h : ∀ i : Int, 9+↑t≤i → run (input n g a b (saved w)) t i=
      run (input n g c d (saved v)) t i) : a=c ∧ b=d ∧ w=v := by
  have eq := Seven.Life.independent (extent n g a b w 0) (extent n g c d v 0)
    (t:=t) (u:=run (input n g a b (saved w)) t)
    (v:=run (input n g c d (saved v)) t) (fun _ _ => rfl) (fun _ _ => rfl) h
  simp only [run] at eq
  have k := remote n g
  have f := eq (first n g) (by omega)
  have s := eq (second n g) (by omega)
  rw [raw,raw n g c d,if_pos rfl,if_pos rfl] at f
  rw [raw,raw n g c d,if_neg (by omega : second n g≠first n g),if_neg (by omega : second n g≠first n g),if_pos rfl,if_pos rfl] at s
  have e : saved w=saved v := by
    apply Nat.eq_of_testBit_eq
    intro j
    have q := eq (tailStart n g+↑j) (by omega)
    rw [after,after] at q
    exact q
  apply Seven.Jump.recover n g a b w (k:=0)
  intro j
  rw [Seven.Jump.encoded,Seven.Jump.encoded,f,s,e]

end Rule30.Quick.LampRelay
