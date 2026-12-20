import Rule30.HiddenFollowLoop
import Rule30.HiddenTilePaceCold

/-!
At an arbitrary relay passage the next two tape symbols determine
a common region. The first 78 rays are still on the low side of
the moving front. Above them the relay certificate supplies the
current symbol's shared prefix.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def bottom (c : Bool) (t : Nat) :=
  (2^52*clock c t+2^26*clock c t+clock false t)%2^78

def field (b c : Bool) (t : Nat) := 2^78*(Relay.table b t).low+bottom c t

set_option maxHeartbeats 5000000 in
theorem bottom_ok : ∀ c, ∀ t : Fin 17, ∀ i : Fin 78,
    (bottom c t.val).testBit i.val=braid (tags (fun _ => c)) t.val (↑i.val-78) := by
  decide +kernel

variable {x : Row} {j : Int} {a : Data} {t k p : Nat}

theorem lower (h : Cold x j a t) : Strip x (j-78) 78 (bottom (a 0) t) := by
  intro i hi
  have q := bottom_ok (a 0) ⟨t%17,Nat.mod_lt _ (by decide)⟩ ⟨i,hi⟩
  dsimp only [bottom,braid,lane] at q
  rw [clock_mod,clock_mod,clock_mod] at q
  rw [h _ (by omega),show j-78+↑i-j=↑i-78 by omega,braid,lane,bottom,q]
  unfold tags
  rw [show (-1-((↑i-78:Int)/26)).toNat/3=0 by omega]

abbrev Enough (r : Stage) := r.low<2^r.bits ∧ ∀ i : Fin r.count, r.bits≤r.width i.val

theorem common {r : Stage} (e : Enough r) (h : r.On x j) : Strip x j r.bits r.low := by
  obtain ⟨i,l,p⟩ := h
  apply p.trim (e.2 ⟨i,l⟩)
  rw [Stage.value,Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt e.1]

private theorem block {r : Stage} (e : Enough r)
    (z : Cold x (j-78) (Relay.tail a) t) (p : r.On x (j-78)) :
    Strip x (j-156) (78+r.bits) (2^78*r.low+bottom (a 1) t) := by
  have lo : Strip x (j-78-↑(78:Nat)) 78 (bottom (a 1) t) :=
    lower (x:=x) (j:=j-78) (a:=Relay.tail a) (t:=t) z
  have b : bottom (a 1) t<2^78 := Nat.mod_lt _ (by decide)
  rw [show j-156=j-78-↑(78:Nat) by omega]
  exact Pace.join (x:=x) (j:=j-78) (l:=78) (k:=r.bits) (u:=bottom (a 1) t)
    (v:=r.low) lo (common e p) b

theorem region (h : Warm x j a) (u : t≤68) (e : Enough (Relay.table (a 0) t)) :
    Strip (frame x t) (j-156) (78+(Relay.table (a 0) t).bits) (field (a 0) (a 1) t) := by
  obtain ⟨z,r⟩ := h.strip t u
  exact block (r:=Relay.table (a 0) t) (x:=frame x t) (j:=j) (a:=a) (t:=t) e z r

theorem cone (h : Strip x j k p) (m n : Nat) (l : m+n≤k) :
    Strip x (j+↑m) n ((p>>>m)%2^n) := by
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    show j+↑m+↑i=j+↑(m+i) by omega,h _ (by omega)]

end Rule30.HiddenFollow.Loop
