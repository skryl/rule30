import Rule30.QuickLifetimePort

/-!
Only sites 9 and 10 vary with the inputs. The finite layout uses
the same two periodic tails as the remote memory construction.
-/
namespace Rule30.Quick.Seven.Life.Preload
open Lifetime (background ground)
open Jump (saved)

private theorem offset (i : Nat) : ground 23 (i+874)=background i := by
  have p (k t j : Nat) : Lifetime.field (t+7*k) (j+143*k+16)=Lifetime.field t (j+16) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc j,Lifetime.skew,ih]
  rw [show i+874=i+143*6+16 by omega]
  exact congrArg Prod.fst (p 6 11 i)

variable (p q : Bool) (w : List Bool)

theorem after (y j : Nat) : seed p q y (17+↑j)=y.testBit j := by
  rw [seed,initial,show (17:Int)+↑j=1+↑(16+j:Nat) by omega,Decade.east,
    payload,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le ((show ∀ a b : Bool, pattern a b<2^16 by decide) (!p) (!q))
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤16+j)))]
  simp [show 16+j-16=j by omega]

theorem tail (y i : Nat) : seed p q y (-↑(i+874))=background i := by
  rw [seed,initial,Decade.west,offset]

def size (w : List Bool) := 891+(w.drop 2).length
def body (w : List Bool) := seed (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2))

def encoding : Encoding where
  left := ⟨List.ofFn (fun i : Fin 2145 => background i.val),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := -873
  data w := List.ofFn fun i : Fin (size w) => body w (-873+↑i.val)

theorem layout : encoding.row w=body w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -873
  · rw [if_pos (show i<encoding.start w from lo)]
    let j := (-874-i).toNat
    have h : encoding.left.read (encoding.start w-i-1).toNat=background j := by
      simp only [encoding,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      rw [show (-873-i-1).toNat=j by unfold j;omega]
      exact Lifetime.background_mod j
    rw [h,body,show i= -↑(j+874) by unfold j;omega,tail]
  rw [if_neg (show ¬i<encoding.start w from lo)]
  have l : (encoding.data w).length=size w := List.length_ofFn
  have s : encoding.start w= -873 := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -873+↑(i- -873).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-17).toNat
    have t : (w.drop 2).length+1≤j := by unfold j;unfold size at h;omega
    rw [body,show i=17+↑j by unfold j;unfold size at h;omega,
      after,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded : encoding.row (p::q::w)=seed p q (saved w) := by rw [layout];rfl

theorem physical (i : Int) :
    encoding.row (p::q::w) i=if i=9 then p else if i=10 then q else encoding.row (false::false::w) i := by
  rw [encoded,encoded,raw]

theorem starts :
    let z := encoding.row (p::q::w)
    let u := run z (first (!p))
    ¬Cue z ∧ NextCue z (first (!p)) ∧ u 8=(!p) ∧ u 10=q ∧ Live u := by
  rw [encoded]
  have e := head p q (saved w)
  have a := autonomous e
  refine ⟨a.1,a.2.1,a.2.2.1,?_,Or.inr ⟨_,_,_,e,rfl⟩⟩
  have h := (data e).2.2
  unfold operand at h
  exact Bool.not_inj h

theorem computes :
    let z := encoding.row ((!p)::(!q)::w)
    let u := run z (first p)
    let y := run u (latency p q)
    ¬Cue z ∧ NextCue z (first p) ∧ u 8=p ∧ operand u=q ∧
      NextCue u (latency p q) ∧ y 8=Quick.nand p q ∧ Port y := by
  rw [encoded]
  have e := head (!p) (!q) (saved w)
  rw [Bool.not_not,Bool.not_not] at e
  have h := autonomous e
  exact ⟨h.1,h.2.1,h.2.2.1,(data e).2.2,h.2.2.2⟩

theorem direct :
    let z := encoding.row (p::q::w)
    let u := run z (first (!p))
    let y := run u (latency (!p) (!q))
    let t := latency (p || q) (p || q)
    y 8=(p || q) ∧ NextCue y t ∧ run y t 8=(!(p || q)) := by
  rw [encoded]
  have h := (autonomous (head p q (saved w))).2.2.2.2
  have a := natural h.2
  have b : Quick.nand (!p) (!q)=(p || q) := by cases p <;> cases q <;> decide
  dsimp only at a
  rw [h.1,b] at a
  exact ⟨h.1.trans b,a.1,a.2.2⟩

end Rule30.Quick.Seven.Life.Preload
