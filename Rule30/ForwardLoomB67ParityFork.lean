import Rule30.ForwardLoomB67ParityLane

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

def stride (h : Nat) := 2^(h+2)
def right (m h n : Nat) := 2^h-2*(m*n)
def left (m h j n : Nat) := 2^h*2-m*n-j
def Fits (m h n : Nat) := 2*(m*n)+3*m≤2^h

def gated (m h j : Nat) (w v : Word) :=
  load m (right m h w.length) w (tile (stride h) m (left m h j w.length) v)

def generated (P : Word) (m h j : Nat) (w v : Word) :=
  cargo P m (right m h w.length) w (tile (stride h) m (left m h j w.length) v)

variable {P : Word} {m j h : Nat} {w : Word}

theorem ample (m n : Nat) : Fits m (2*(m*n)+3*m) n :=
  Nat.le_of_lt (Nat.lt_two_pow_self)

theorem space (m j h n : Nat) (g : Fits m h n) :
    left m h j n+3*m≤stride h := by
  unfold stride left
  unfold Fits at g
  rw [(quarters h).1]
  omega

theorem location (p : Pulse P m j) (g : Fits m h w.length) :
    stride h/2=(leaves P m false w).length+
      (left m h j w.length+j+cost m (parity w)) := by
  have c := (sizes P m p.len w).1
  have d := p.lt
  unfold Fits at g
  unfold left stride
  rw [(quarters h).2.2]
  omega

theorem total (p : Pulse P m j) (g : Fits m h w.length) (v : Word) :
    (generated P m h j w v).length=stride h*v.length+stride h/4 := by
  rw [generated,cargo_length P m _ p.len,tile_width p.len (space m j h _ g)]
  have z : stride h/4=2^h := (quarters h).2.1
  unfold Fits at g
  unfold right
  omega

theorem action (p : Pulse P m j) (g : Fits m h w.length) (v : Word)
    (i : Nat) (hi : i<v.length) :
    (generated P m h j w v)[stride h*i+stride h/2]?=(choose (parity w) v)[i]? := by
  have d := location p g
  have u := space m j h _ g
  have l := displacement p u (parity w)
  have b := Nat.mul_le_mul_left (stride h) hi
  rw [Nat.mul_succ] at b
  rw [generated,cargo,List.getElem?_append_right (by omega),
    show stride h*i+stride h/2-(leaves P m false w).length =
      stride h*i+(left m h j w.length+j+cost m (parity w)) by omega,
    List.getElem?_append_left (by rw [tile_width p.len u];omega),sample p u _ _ _ hi]

theorem fork (p : Pulse P m j) (g : Fits m h w.length) (v : Word) :
    (machine P).state (false,gated m h j w v) (2+(h+2))=
      (false,(choose (parity w) v).flatMap (emit P)) := by
  rw [Weave.Machine.advance,gated,flow P m _ p.len]
  exact progression P (generated P m h j w v) (stride h) h v.length rfl
    (total p g v) _ (choose_length _ _) (action p g v)

theorem outcome (p : Pulse P m j) (g : Fits m h w.length) (v : Word) :
    Weave.Stops (machine P).compile (false,gated m h j w v) ↔
      parity w=true ∨ Weave.Stops (machine P).compile (false,v.flatMap (emit P)) := by
  rw [shifted _ _ (2+(h+2)),fork p g]
  cases parity w
  · simp [choose]
  rw [choose,if_pos rfl,Z,emit_zeros]
  exact iff_of_true (zeros _ _ _) (Or.inl rfl)

end Rule30.ForwardLoom.B67.Parity
