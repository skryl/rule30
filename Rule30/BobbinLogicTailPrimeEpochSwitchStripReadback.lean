import Rule30.BobbinLogicTailPrimeEpochSwitchStripRecall

/-! The physical west boundary records one result. At that boundary
the control cells use the earlier bit a second time. -/
namespace Rule30.WriteChain.Strip

theorem place_add (w : Word) (s t : Nat) : place w (s+t)=place w s+place (evolve w s) t := by
  have a := width w (s+t)
  have b := width w s
  have c := width (evolve w s) t
  rw [add] at a
  omega

theorem padAppend (n : Nat) (a z : Word) : pad n a++z=pad n (a++z) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => false::true::x) ih

namespace Launch.Pins

def returnDate (k : Nat) (b q : Bool) := 4+2*count k+moment b q

private theorem capture {w : Word} {t : Nat} {b q : Bool} (h : normal w)
    (e : (forward w t).take (mark b q).length=mark b q) :
    place w t=amount b q ∧ Pair (evolve w t) false b := by
  have g := List.take_append_drop (mark b q).length (forward w t)
  rw [e] at g
  generalize (forward w t).drop (mark b q).length=z at g
  rw [mark,padAppend,extension] at g
  have a := congrArg trim g
  have l : trim (evolve w t)=evolve w t := h.always t
  rw [unpad,unpad,l] at a
  have r : evolve w t=false::false::false::b::z := a.symm
  have c := congrArg List.length g
  rw [padSize,padSize,r] at c
  simp only [List.cons_append,List.nil_append] at c
  exact ⟨by omega,by rw [r];exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem returned (k : Nat) (b q : Bool) (v : Word) :
    let u := install k b q v
    let s := returnDate k b q
    place u s=5+count k+amount b q ∧ Pair (evolve u s) false b := by
  obtain ⟨e,p,_⟩ := arrived (2*k+2) b (guard q v) (Nat.le_refl (count k))
  change evolve (install k b q v) (4+2*count k)=
    stock (count k-count k) b (body b (state b q v) (count k)) at e
  change place (install k b q v) (4+2*count k)=5+count k at p
  rw [Nat.sub_self] at e
  obtain ⟨a,c⟩ := capture (active _ _ _).1 (seen k b q v)
  dsimp only
  rw [returnDate,add,place_add,p,e,a]
  exact ⟨rfl,c⟩

theorem reuse (k : Nat) (b q : Bool) (v : Word) :
    let u := install k b q v
    let t := date k
    let x := run (seed u) t
    let s := returnDate k b q
    let w := evolve u s
    let i := 7+count k+(x (↑t+5)).toNat
    x (↑t+5)=(!(q && b)) ∧ place u s=i ∧ Paint (run (seed u) s) i w ∧
      Pair w false b ∧ Delay w (if b then 6 else 2) ∧
      rewind w s=u ∧ (∀n,Live u n) := by
  have a := (gates k b q v).2.2.2.1
  obtain ⟨e,h⟩ := returned k b q v
  have r : Root (install k b q v) := stamped _ _ _
  rw [amount] at e
  dsimp only
  rw [a]
  have p : place (install k b q v) (returnDate k b q)=7+count k+(!(q && b)).toNat := by omega
  refine ⟨rfl,p,?_,h,?_,roundTrip r.1 _,r.live⟩
  · rw [←p]
    exact running _ _
  cases b with
  | false => exact h.delay2
  | true => exact h.delay6

end Launch.Pins
end Rule30.WriteChain.Strip
