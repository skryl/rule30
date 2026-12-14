import Rule30.QuickLifetimeRoute

/-!
The same periodic backgrounds work for every distance, input,
truth table and finite suffix.
-/
namespace Rule30.Quick.Seven.Life
open Jump (saved time)
open Lifetime (background Aligned)

def margin (n : Nat) := 40342+715*n

theorem pole (n : Nat) (s : Bool) : Aligned (left n s) (margin n) := by
  have p : Aligned (Lifetime.ground 11) 16 := fun _ => rfl
  have q : Aligned (socket s) (16+429) := Lifetime.short _ _ p (control s) 0
  rw [show margin n=16+429+(39897+715*n) by unfold margin;omega]
  exact Lifetime.series n _ _ q Jump.schedule 0

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem tail (u j : Nat) :
    initial n g a b u (-↑(j+margin n))=background j := by
  rw [initial,Decade.west];exact pole _ _ _

def size (n : Nat) (w : List Bool) := margin n+time n+38+(w.drop 2).length
def origin (n : Nat) : Int := 1-↑(margin n)
def body (n : Nat) (g : Fin 16) (w : List Bool) :=
  initial n g (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2))
def code (n : Nat) (g : Fin 16) : Encoding where
  left := ⟨List.ofFn fun i : Fin 2145 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := origin n
  data w := List.ofFn fun i : Fin (size n w) => body n g w (origin n+↑i.val)

theorem encoding : (code n g).row w=body n g w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin n
  · rw [if_pos (show i<(code n g).start w from lo)]
    let j := (origin n-i-1).toNat
    have h : (code n g).left.read ((code n g).start w-i-1).toNat=background j := by
      simp only [code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact Lifetime.background_mod j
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

end Rule30.Quick.Seven.Life
