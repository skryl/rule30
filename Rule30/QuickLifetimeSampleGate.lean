import Rule30.QuickLifetimeSampleRear

/-!
At the sample tick, site 10 is an ordinary second input. A change
only there to either bit yields the NOR of the stored bit and the
replacement at site 7 three ticks later, and again five ticks later.
This local comparison uses just the short prefix at the sample tick.
-/
namespace Rule30.Quick.Seven.Sampler
open Decade (packed)
open Life (late)

def nor (v b : Bool) := !(v || b)
def poke (u : Row) (b : Bool) : Row := fun i => if i=10 then b else u i
def set10 (x : Nat) (b : Bool) := if x.testBit 9=b then x else x ^^^ 512

private theorem bit10 (x : Nat) (b : Bool) (i : Nat) :
    (set10 x b).testBit i=if i=9 then b else x.testBit i := by
  by_cases e : i=9
  · subst i
    cases h : x.testBit 9 <;> cases b <;> simp [set10,h,Nat.testBit_xor] <;> decide
  have f : (512:Nat).testBit i=false := Nat.testBit_two_pow_of_ne (n:=9) (by omega)
  simp [set10,e]
  split <;> simp [f]

theorem altered (d x : Nat) (b : Bool) : poke (frame d x) b=frame d (set10 x b) := by
  funext j
  rw [poke,frame,frame]
  by_cases neg : j≤0
  · rw [if_neg (by omega),packed,packed,if_pos neg,if_pos neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [Decade.east,Decade.east,bit10]
  split <;> split <;> first | rfl | omega

theorem late_fires (d x : Nat) : Life.late.fires (frame d x) ↔ x%256=234 := by
  simpa [frame,Life.late] using Lifetime.fires 0 8 234 (by decide) (by decide) (current d) x

def section19 (t : Nat) := schedule (19+t)
def load (x : Nat) (b : Bool) (t : Nat) := Decade.word (set10 x b) section19 t

abbrev Claim (v b : Bool) (x : Nat) :=
  (∀ i : Fin 5, Decade.Matches (section19 i.val) (load x b i.val)) ∧
  (load x b 1).testBit 7=v ∧ (load x b 3).testBit 6=nor v b ∧
  (load x b 3%256=234 ↔ nor v b=true) ∧ (load x b 5).testBit 6=nor v b

abbrev Eligible (v : Bool) (x : Nat) := if v then x%256=170 else x%512=250

private theorem finite : ∀ v b : Bool, ∀ i : Fin 16,
    let x := (if v then 170 else 250)+256*i.val
    Eligible v x → Claim v b x := by decide +kernel

variable {v : Bool} {x : Nat}

theorem claim (h : Eligible v x) (b : Bool) : Claim v b x := by
  let y := x%4096
  have y1 : y=(if v then 170 else 250)+256*(y/256) := by
    unfold Eligible at h
    unfold y
    cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega
  have r : Claim v b y := by
    have p := finite v b ⟨y/256,by unfold y;omega⟩
    dsimp only at p
    rw [←y1] at p
    apply p
    unfold Eligible at h ⊢
    unfold y
    cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega
  have g (n t : Nat) (l : n+t≤12) : Agree (load x b t) (load y b t) n := by
    apply Decade.agree
    intro i e
    rw [bit10,bit10,Agree.truncate x 12 i (by omega)]
  refine ⟨?_,(g 8 1 (by decide) 7 (by decide)).trans r.2.1,
    (g 7 3 (by decide) 6 (by decide)).trans r.2.2.1,?_,
    (g 7 5 (by decide) 6 (by decide)).trans r.2.2.2.2⟩
  · intro i
    rw [Decade.Matches,g 1 i.val (by omega) 0 (by decide)]
    exact r.1 i
  have e : load x b 3%256=load y b 3%256 := Twenty.equal_mod (g 8 3 (by decide))
  rw [e]
  exact r.2.2.2.1

theorem path (h : Eligible v x) (b : Bool) (d : Nat) (l : d≤5) :
    run (poke (frame 19 x) b) d=frame (19+d) (load x b d) := by
  induction d with
  | zero => exact altered _ _ _
  | succ d ih =>
    rw [run,ih (by omega),tick (d:=19+d) ((claim h b).1 ⟨d,l⟩) (by omega)]
    rfl

def Gate (u : Row) (v b : Bool) :=
  run u 1 8=v ∧ run u 3 7=nor v b ∧
  (Life.late.fires (run u 3) ↔ nor v b=true) ∧ run u 5 7=nor v b

theorem sense (h : Eligible v x) (b : Bool) : Gate (poke (frame 19 x) b) v b := by
  rw [Gate,path h _ _ (by decide),path h _ _ (by decide),path h _ _ (by decide),late_fires]
  exact (claim h b).2

theorem natural (h : Eligible v x) : Gate (frame 19 x) v (frame 19 x 10) := by
  have e : poke (frame 19 x) (frame 19 x 10)=frame 19 x := by
    funext i
    rw [poke]
    split <;>simp_all
  exact e ▸ sense h (frame 19 x 10)

end Rule30.Quick.Seven.Sampler
