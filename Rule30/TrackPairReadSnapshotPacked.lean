import Rule30.TrackPairReadSnapshotBand

/-! The suffix filter and residual length use the same packed
arithmetic as the original address calculation. No comparison
with the actual input occurs before the one-row query. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Queue (Panel panel body)
open Pulse (Word)
open TrackFlag.Walk (valid wins plan)
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem suffix (h v : Word) (m : Nat) (a : m≤h.length) :
    body h / height m=body v ↔ h=h.take m++v := by
  have u : (h.take m).length=m := by rw [List.length_take,Nat.min_eq_left a]
  have t : body (h.take m)<height m := by
    have g := Queue.bounded (h.take m)
    rw [u] at g
    exact g
  have l (w : Word) : body (h.take m++w)/height m=body w := by
    rw [Queue.append,u,Nat.add_comm]
    change (height m*body w+body (h.take m))/height m=_
    rw [Nat.mul_add_div (by unfold height;exact Nat.two_pow_pos _),Nat.div_eq_of_lt t,Nat.add_zero]
  constructor
  · intro b
    have f := l (h.drop m)
    rw [List.take_append_drop,b] at f
    rw [digit _ _ f,List.take_append_drop]
  intro b
  exact (congrArg (fun u => body u/height m) b).trans (l v)

open Wide (bits guard pitch spread rep fill getLength compact)

def filter (p : CTS.Program) (n x : Nat) : Option Nat :=
  if n=0 then some 0 else
  let s := guard p n
  let t := pitch p n
  let r := 2^t
  let flags := spread t n x
  let src := (4*rep r n+2*flags)%(r-8)
  let sizes := fill p List.length r n flags
  let chunks := fill p body r n flags
  let m := n-getLength r n sizes
  if src/height m=compact s n sizes chunks then some m else none

instance (p : CTS.Program) (e : Nat) : Decidable (possible p e) := by
  unfold possible wins
  infer_instance

theorem residual (p : CTS.Program) (e : Nat) :
    (initial p e).length=(plan p e).length-(written p (plan p e)).length := by
  simp only [initial,List.length_take,Nat.min_eq_left (Nat.sub_le ..)]

open Wide hiding plan in
theorem filterCorrect {p : CTS.Program} {e : Nat} (y : valid p e) :
    filter p (plan p e).length (bits (plan p e))=
      if possible p e then some (initial p e).length else none := by
  let w := plan p e
  have l : (written p w).length≤w.length := y.2
  rw [residual]
  change filter p w.length (bits w)=(if w=w.take (w.length-(written p w).length)++written p w then
    some (w.length-(written p w).length) else none)
  by_cases z : w.length=0
  · have h : w=[] := by simpa using z
    rw [h]
    rfl
  have u : 0<w.length := by omega
  obtain ⟨h,_,_,k,_⟩ := Wide.room p w.length
  have m : guard p w.length+1≤pitch p w.length := Nat.le_mul_of_pos_right _ u
  have a : w.length<pitch p w.length := by omega
  have b : 1<pitch p w.length := by omega
  have v := Nat.pow_le_pow_right (by decide : 0<2) m
  have t := source w a b (by omega)
  have f : fill p List.length (2^(pitch p w.length)) w.length
      (spread (pitch p w.length) w.length (bits w))=
      poly (2^(pitch p w.length)) (lengths (raw p w)) w.length :=
    filled p _ rfl w a b
  have g : fill p body (2^(pitch p w.length)) w.length
      (spread (pitch p w.length) w.length (bits w))=
      poly (2^(pitch p w.length)) (codes (raw p w)) w.length :=
    filled p _ rfl w a b
  simp only [filter,if_neg z,t,f,g,sizeCorrect p w u,packCorrect p w u l,
    suffix w (written p w) _ (Nat.sub_le ..)]

def count (p : CTS.Program) (e : Nat) :=
  let b := base p e
  let q := panel p
  let n := (b/Serial.scale q).log2/4
  let x := b/Serial.width q n
  let a := x%2^n
  let k := Wide.drop (2^n+a)
  filter p (n-k) (a/2^k)

theorem countCorrect {p : CTS.Program} {e : Nat} (y : valid p e) :
    count p e=if possible p e then some (initial p e).length else none := by
  let q := panel p
  let n := (base p e/Serial.scale q).log2/4
  let x := base p e/Serial.width q n
  obtain ⟨_,b,c⟩ := Wide.fromLabel n x
  simp only [count]
  rw [b,c]
  exact filterCorrect y

end Rule30.TrackPairRead.Snapshot
