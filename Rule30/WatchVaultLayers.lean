import Rule30.WatchVaultWindow

/-!
A bounded interval of the moving data distinguishes any prescribed
number of successive store visits, uniformly over the starting visit.
The bound can be very large. There is no claim that the AND receiver
can address an arbitrary site of the interval.
-/
namespace Rule30.Watched.Control.Motion.Vault

open FeedRail

def window (d m : Nat) :=
  let c := invert d
  horizon c.ticks (m*c.ticks) (m*c.span) 47

theorem visit {s : Slot} {x : Nat} (h : s.pattern.has x) (c : Cmd) (k : Nat) :
    (state [c] s k).pattern.has (data [c] x k) ∧
    frame (looping c x) (k*c.ticks) (k*c.span)=looping c (data [c] x k) := by
  have u : duration [c]=c.ticks ∧ travel [c]=c.span := by
    rw [(sizes c []).1,(sizes c []).2];exact ⟨rfl,rfl⟩
  simpa only [looping,rounds,offset,u.1,u.2] using again (cs:=[c]) (by simp) h k

theorem window_le {m n : Nat} (d : Nat) (a : m≤n) : window d m ≤ window d n := by
  let c := invert d
  have t := Nat.mul_le_mul_right c.ticks a
  have w := Nat.mul_le_mul_right c.span a
  have e := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.mul_le_mul_left 2 t)
  dsimp only [c] at t w e
  unfold window horizon
  dsimp only
  omega

theorem distinguish {s : Slot} {x : Nat} (h : s.pattern.has x) (d k m : Nat)
    (pos : 0<k) (le : k≤m) :
    x%2^(window d m) ≠ data [invert d] x k%2^(window d m) := by
  let c := invert d
  let t := c.ticks
  let w := c.span
  let z := looping c x
  obtain ⟨a,b⟩ := restarted h c
  have back : ∀ j≤0,z j=frame z t w j := by
    intro j e
    rw [b]
    simp only [z,looping,forever,Loop.source,build,if_pos e]
  have change : z 47≠frame z t w 47 := by
    rw [b]
    change x.testBit 46≠(result c.code x).testBit 46
    rw [s.value h,(c.next s).value a,c.next_bit]
    unfold c invert
    simp
  have wt : w≤t := by unfold w t Cmd.span Cmd.ticks;omega
  have ht : 0<t := by unfold t Cmd.ticks;omega
  have bad := no_return (T:=k*t) (W:=k*w) (i:=47)
    (Nat.mul_pos pos ht) (Nat.mul_le_mul_left k wt) back change
  intro eq
  apply bad
  intro j e
  rw [(visit h c k).2]
  unfold z looping forever Loop.source
  rw [build,build]
  split
  · rfl
  have g := window_le d le
  change j≤↑(window d k) at e
  have l : (j-1).toNat<window d m := by omega
  exact (Match.same eq _ l).trans (Rule30.Watched.initial _ _ _ l).symm

theorem data_add (cs : List Cmd) (x a b : Nat) :
    data cs x (a+b)=data cs (data cs x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,data,ih,data]

theorem successive {s : Slot} {x : Nat} (h : s.pattern.has x) (d start m : Nat) :
    ∀ i j : Fin (m+1), data [invert d] x (start+i.val) % 2^(window d m) =
      data [invert d] x (start+j.val) % 2^(window d m) → i=j := by
  have diff (i j : Fin (m+1)) (e : i.val<j.val) :
      data [invert d] x (start+i.val)%2^(window d m) ≠
        data [invert d] x (start+j.val)%2^(window d m) := by
    have u := (visit h (invert d) (start+i.val)).1
    have v := distinguish u d (j.val-i.val) m (by omega) (by omega)
    rw [←data_add,show start+i.val+(j.val-i.val)=start+j.val by omega] at v
    exact v
  intro i j e
  apply Fin.ext
  by_cases a : i.val<j.val
  · exact False.elim (diff i j a e)
  by_cases b : j.val<i.val
  · exact False.elim (diff j i b e.symm)
  omega

end Rule30.Watched.Control.Motion.Vault
