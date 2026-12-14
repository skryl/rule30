import Rule30.QuickTwentyLoop

/-!
The receiver certificate uses twelve extra bits at the
receiver. In the quiet case the wave is still at least three cycles
away. In the pulse case the verified continuation set of the wave
provides the necessary six bits beyond the fixed leading word.
-/
namespace Rule30.Quick.Seven.Repeater
open Jump (Form source time mask cert)

private def offset15 (z : Row) : Row := fun i => z (15+i)

private theorem shifted (x : Row) (t : Nat) (i : Int) :
    run (offset15 x) t i=run x t (15+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show (15:Int)+(i-1)=15+i-1 by omega,
      show (15:Int)+(i+1)=15+i+1 by omega]

private theorem later {x : Row} {j : Int} (h : Seen strip0 x j 0) :
    Seen strip0 (offset15 x) (j-15) 0 := by
  have a := h.aligned
  refine ⟨by omega,?_,?_,?_⟩
  · intro i l
    rw [offset15,h.before _ (by omega),shift _ _ _ (by decide)]
  · intro i l
    rw [offset15,show 15+(j-15+↑i)=j+↑i by omega]
    exact h.inside _ l
  obtain ⟨k,l,p⟩ := h.after
  refine ⟨k,l,?_⟩
  intro i e
  rw [offset15,show 15+(j-15+↑strip0.size+↑i)=j+↑strip0.size+↑i by omega]
  exact p _ e

private theorem broad (k : Nat) {x : Row} (h : Seen strip0 x (15*(k:Int)-15) 0)
    (t : Nat) (l : t+210≤70*k) (i : Int) (e : i≤40) :
    run x t i=base t i := by
  induction k generalizing x t with
  | zero => omega
  | succ k ih =>
    by_cases r : t<70
    · by_cases p : k=2
      · subst k
        rw [show t=0 by omega,run]
        by_cases z : i<30
        · exact h.before _ z
        obtain ⟨j,m,rfl⟩ : ∃ j : Nat, j<11 ∧ i=30+↑j := ⟨(i-30).toNat,by omega,by omega⟩
        rw [show (30:Int)=15*↑(2+1:Nat)-15 by decide,h.inside _ (by change _<47;omega)]
        exact (show ∀ a : Fin 11, strip0.bits.testBit a.val=base 0 (30+↑a.val)
          by decide +kernel) ⟨j,m⟩
      have w := (complete (later h)).2 t r |>.2.2.2 (by omega) (i-15) (by omega)
      rw [shifted,show 15+(i-15)=i by omega,Nat.zero_add] at w
      rw [w,←shift t 15 (i-15) (by decide),show 15+(i-15)=i by omega]
    have u := (complete h).1.restart (s:=strip0) (by decide +kernel)
    rw [show 15*(↑(k+1:Nat):Int)-15-15=15*↑k-15 by omega] at u
    rw [show t=70+(t-70) by omega,run_add,ih u _ (by omega),base,base,
      show (70+(t-70))%7=(t-70)%7 by omega]

private theorem lag : ∀ f : Form, ∀ a b : Bool,
    Jump.pulse f a b=false → 4242+210≤(cert f a b).1+70*((cert f a b).2.1+2) := by
  decide +kernel

abbrev OptionIndex := Fin 41

def payload (p : Bool) (i : OptionIndex) :=
  if p then (strip0.bits >>> 16) ||| (strip0.guard.word i.val <<< 31)
  else (0x2887*32769*1073741825) >>> 1

private theorem data (z : Row) (h : Seen strip0 z (-15) 0) :
    ∃ i : OptionIndex, Jump.Fits z (payload true i) 37 := by
  obtain ⟨j,l,e⟩ := h.after
  refine ⟨⟨j,l⟩,?_⟩
  intro k hk
  simp only [payload,↓reduceIte,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases y : k<31
  · rw [decide_eq_false (show ¬31≤k by omega),Bool.false_and,Bool.or_false,
      show (1:Int)+↑k= -15+↑(16+k:Nat) by omega,h.inside _ (by change _<47;omega)]
  rw [decide_eq_true (by omega : 31≤k),Bool.true_and,
    Nat.testBit_lt_two_pow (show strip0.bits<2^(16+k) from
      Nat.lt_of_lt_of_le (show strip0.bits<2^47 by decide) (Nat.pow_le_pow_right (by decide) (by omega))),
    Bool.false_or,show (1:Int)+↑k= -15+↑strip0.size+↑(k-31) by change _= (-15:Int)+↑(47:Nat)+↑(k-31);omega]
  exact e _ (by change _<11;omega)

theorem signal (n : Nat) (f : Form) (a b : Bool) :
    ∃ i : OptionIndex, Jump.Fits (run (source n f a b) (time n)) (payload (Jump.pulse f a b) i) 37 := by
  have l : Loaded (source n f a b) 60 n (mask f a b) := fun _ _ => rfl
  obtain ⟨r,s,u⟩ := Jump.certified f a b
  cases p : Jump.pulse f a b
  · have v := lag f a b p
    have h := l.enters r
    let t := (cert f a b).1
    refine ⟨0,?_⟩
    intro i hi
    rw [show time n=t+(time n-t) by unfold t time;omega,run_add,broad _ h _ (by unfold t time;omega)
        _ (by omega),base,show (time n-t)%7=0 by have := r.2.1;unfold time t;omega]
    exact (show ∀ j : Fin 37, base 0 (1+↑j.val)=(payload false 0).testBit j.val by
      decide +kernel) ⟨i,hi⟩
  rw [p,if_pos rfl] at u
  have q := (l.flight r (by unfold offset;omega)).2.2.1
  rw [show time n=(cert f a b).1+70*(n+(cert f a b).2.1+2) by unfold time;omega]
  exact data _ q

end Rule30.Quick.Seven.Repeater
