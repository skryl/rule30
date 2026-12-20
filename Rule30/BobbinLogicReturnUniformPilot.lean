import Rule30.BobbinLogicReturnUniformOnline
import Rule30.BobbinLogicReturnNormal

/-!
A fixed leading tape can be kept live through every phase sequence
of a prescribed length. The first resulting high has a phase given by
the current write position plus a known offset from the earlier ones.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act below rep history)
open Branch (rank sec Same)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def Live (h : Nat) (m : Tape) := ∀ s : Tape, s.length ≤ h → below m s ≠ []

theorem pilot (h : Nat) : ∃ m, Same h m [] ∧ Live h m := by
  obtain ⟨w,u⟩ := uniform (h+2)
  let m := rep w (5^rank h)
  have g : Same h m [] := by
    intro s l
    have t := Branch.cancel w s
    rw [l] at t
    rw [Action.none]; exact t
  refine ⟨m,g,?_⟩
  intro s l e
  let t : Tape := List.replicate (h+2-s.length) 0
  have d : (s++t).length=h+2 := by rw [List.length_append,List.length_replicate];omega
  have z : act m (s++t)=s++t := by
    rw [Action.extend,g.smaller l s rfl,e,Action.none,Action.none]
  have b := (u _ (by omega) _ d _).mp z
  have a : rank h < rank (h+2) := by unfold rank;omega
  have b' : 5^(rank h+1) ∣ 5^rank h := Nat.dvd_trans (Nat.pow_dvd_pow _ a) b
  rw [Nat.pow_succ] at b'
  have v : 5 ∣ 1 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (a := 5) (n := rank h) (by decide))
    (by rw [Nat.mul_one];exact b')
  contradiction

theorem emitted (s : State) (n : Nat) :
    (turns s n).ones = below s.ones (history s n) := by
  have e := Block.follows s.write s.ones s.ones n (fun _ _ => rfl)
  exact congrArg State.ones e

def offset (m : Tape) (s : State) (j : Nat) :=
  (sec (below m (history s j)) 0).headD 0

variable {h j : Nat} {m : Tape}

theorem high (a : Live h m) (l : j<h) (x : State) (b : Tape) (e : x.ones=m++b) :
    ∃ w, (turns x (j+1)).ones = ((turns x j).write + offset m x j)::w := by
  have active : sec (below m (history x j)) 0 ≠ [] := by
    have t := a (history x j++[0]) (by rw [List.length_append,Block.history_size];simp;omega)
    rw [Action.below.append] at t
    exact t
  have split : ∃ z, sec (below m (history x j)) 0 = offset m x j :: z := by
    unfold offset
    cases g : sec (below m (history x j)) 0 with
    | nil => contradiction
    | cons _ z => exact ⟨z,rfl⟩
  obtain ⟨z,d⟩ := split
  let p := (turns x j).write
  have live : (send p (below m (history x j))).ones =
      (p+offset m x j)::Normal.move p z := by
    change sec _ p = _
    rw [Normal.uniform,d]
    rfl
  rw [turns,turn,emitted,e,Action.below.product,send.append]
  change ∃ w, (send p _).ones ++ _ = _
  rw [live]
  exact ⟨_,rfl⟩

def bits (x : State) (j : Nat) : Word :=
  let u := Energy.literal x.write x.ones
  line source u (stamp u j)

theorem birthAt (a : Live h m) (l : j<h) (x : State) (b : Tape) (e : x.ones=m++b) :
    ∃ w, bits x (j+2) = birth ((turns x j).write+offset m x j) ++ w := by
  obtain ⟨z,t⟩ := high a l x b e
  dsimp only [bits]
  rw [stamp,produced,Fifo.exact,Energy.install,t,children,List.flatMap_cons]
  exact ⟨_,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
