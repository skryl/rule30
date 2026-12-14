import Rule30.QuickTwentyEarly

/-!
The initial row is a finite layout with a literal two-bit input,
an unrestricted finite suffix, and the same pair of periodic tails
at every distance. The left period is 155. The right period is one.
-/
namespace Rule30.Quick.Seven.Repeater
open Decade (rewind)
open Jump (saved time)

def margin (n : Nat) := 67709+1085*n

private theorem back (j t : Nat) :
    rewind (Twenty.ground (t+j)) Twenty.schedule t j=Twenty.ground t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [rewind,show t+(j+1)=t+1+j by omega,ih]
    exact Twenty.restore t

private theorem aligned (i : Nat) : Twenty.ground 0 (i+1679)=Decade.ground 0 i := by
  have p := Decade.fixed Twenty.tail Twenty.schedule 0 8 (by decide) i
  rw [show 8=0+8 by decide,back] at p
  rw [show i+1679=i+Decade.span (0+8)+1555 by unfold Decade.span;omega]
  exact p

private theorem pole (n : Nat) (s : Bool) (i : Nat) : left n s (i+margin n)=Decade.ground 0 i := by
  have a : ∀ j, socket s (j+1958)=Decade.ground 0 j := fun j => by
    rw [show j+1958=j+Decade.span 18+1679 by unfold Decade.span;omega]
    exact Decade.fixed aligned _ _ _ (by decide) j
  rw [show i+margin n=i+Decade.span (time n)+1958 by unfold margin Decade.span time;omega]
  exact Decade.fixed a _ _ _ (by unfold time;omega) i

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem tail (u j : Nat) :
    initial n g a b u (-↑(j+margin n))=Decade.ground 0 j := by
  rw [initial,Decade.west,pole]

def size (n : Nat) (w : List Bool) := margin n+time n+38+(w.drop 2).length
def origin (n : Nat) : Int := 1-↑(margin n)
def body (n : Nat) (g : Fin 16) (w : List Bool) :=
  initial n g (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2))
def code (n : Nat) (g : Fin 16) : Encoding where
  left := ⟨List.ofFn fun i : Fin 155 => Decade.ground 0 i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := origin n
  data w := List.ofFn fun i : Fin (size n w) => body n g w (origin n+↑i.val)

theorem encoding : (code n g).row w=body n g w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin n
  · rw [if_pos (show i<(code n g).start w from lo)]
    let j := (origin n-i-1).toNat
    have h : (code n g).left.read ((code n g).start w-i-1).toNat=Decade.ground 0 j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact Jump.ground_mod j
    rw [h,body,show i= -↑(j+margin n) by unfold j;unfold origin at *;omega,tail]
  rw [if_neg (show ¬i<(code n g).start w from lo)]
  have l : ((code n g).data w).length=size n w := List.length_ofFn
  have s : (code n g).start w=origin n := rfl
  dsimp only
  split
  · next h =>
      simp only [code,List.get_eq_getElem,List.getElem_ofFn]
      rw [show origin n+↑(i-origin n).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-↑(time n)-38).toNat
    have t : (w.drop 2).length+1≤j := by unfold j;unfold size origin at h;omega
    rw [body,show i=↑(time n)+38+↑j by unfold j;unfold size origin at h;omega,
      after,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded : (code n g).row (a::b::w)=initial n g a b (saved w) := by
  rw [encoding];rfl

end Rule30.Quick.Seven.Repeater
