import Rule30.LampRelayTail
import Rule30.LampRelayMemory

/-!
For each distance, the left period is common to all truth tables,
both raw operands and all finite suffixes. The right tail is zero.
The input list starts with the two operands and ends in a suffix
whose length is preserved by adding a terminal one.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (time positive saved)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def origin (n : Nat) (g : Fin 16) : Int :=
  1-↑(leftTail n).offset-↑(station (positive g))

def size (n : Nat) (w : List Bool) :=
  (leftTail n).offset+time n+26+(w.drop 2).length

def body (n : Nat) (g : Fin 16) (w : List Bool) :=
  input n g (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2))

def code (n : Nat) (g : Fin 16) : Encoding where
  left := ⟨List.ofFn fun i : Fin (leftTail n).period => panel n (i.val+(leftTail n).offset),
    by rw [List.length_ofFn];exact (leftTail n).pos⟩
  right := ⟨[false],by decide⟩
  start _ := origin n g
  data w := List.ofFn fun i : Fin (size n w) => body n g w (origin n g+↑i.val)

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem encoding : (code n g).row w=body n g w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin n g
  · rw [if_pos (show i<(code n g).start w from lo)]
    let j := (origin n g-i-1).toNat
    have h : (code n g).left.read ((code n g).start w-i-1).toNat=
        panel n (j+(leftTail n).offset) := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact (leftTail n).mod j
    rw [h,body,input,view,initial,
      show ↑(station (positive g))+i= -(↑(j+(leftTail n).offset):Int) by
        unfold j;unfold origin at *;omega,Decade.west]
  rw [if_neg (show ¬i<(code n g).start w from lo)]
  have l : ((code n g).data w).length=size n w := List.length_ofFn
  have s : (code n g).start w=origin n g := rfl
  dsimp only
  split
  · next =>
      simp only [code,List.get_eq_getElem,List.getElem_ofFn]
      rw [show origin n g+↑(i-origin n g).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-tailStart n g).toNat
    have t : (w.drop 2).length+1≤j := by
      unfold j tailStart;unfold size origin at h;omega
    rw [body,show i=tailStart n g+↑j by unfold j;omega,
      after,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded : (code n g).row (a::b::w)=input n g a b (saved w) := by
  rw [encoding];rfl

theorem shared (f : Fin 16) : (code n g).left=(code n f).left ∧
    (code n g).right=(code n f).right := ⟨rfl,rfl⟩

theorem literalInput (i : Int) : (code n g).row (a::b::w) i=
    if i=first n g then a else if i=second n g then b else (code n g).row (false::false::w) i := by
  rw [encoded,encoded,raw]

end Rule30.Quick.LampRelay
