import Rule30.ClockSelectorData

/-!
The clock that ends in an alternating pair acts as a selector. A low
pulse reads its own delay. A high pulse instead reads a bit stored
in an interior phase. The selected bit toggles a physical target.
-/
namespace Rule30.ClockSelector
open ForwardLoom.Weave (pair phase pulse)
open HiddenTile (Strip tick)
open Ruler (frame)

set_option exponentiation.threshold 512

def odd (t : Nat) := decide (t%2 = 1)
def half (t : Nat) := decide (t%4 ≥ 2)

theorem clock (t : Nat) :
    field t < 2^392 ∧ (field t).testBit 0 = odd t ∧
    ((field t).testBit 0 || (field t).testBit 1) = true ∧
    (field t).testBit 163 ≠ (field (t+34)).testBit 163 ∧
    tick (2^392 * pair t + field t) % 2^392 = field (t+1) := by
  have h := waiting_table ⟨t%68,by omega⟩
  dsimp only [odd,field,pair] at h ⊢
  rw [Nat.mod_mod, show t%68%2=t%2 by omega, show t%68%34=t%34 by omega,
    show (t%68+34)%68=(t+34)%68 by omega, show (t%68+1)%68=(t+1)%68 by omega] at h
  exact h

/-- Inputs a and c set the stored bit and the initial target.
The phase p is the phase of the incoming idle clock at tick zero. -/
def stamp (p : Nat) (a : Bool) := p + 34*(!a).toNat

def Loaded (x : Row) (r : Int) (p : Nat) (a c : Bool) :=
  Strip x (r-392) 392 (field (stamp p a)) ∧
  x (r-393) = odd p ∧ x (r-394) = (c ^^ half p)

def Contact (x : Row) (r : Int) (p T : Nat) (s b : Bool) :=
  (∀ t < T, Strip (frame x t) r 2 (pair (p+t))) ∧
  pulse (frame x T) r s ∧ (p+T)%68 = phase s + 34*b.toNat

variable {x : Row} {r : Int} {p T : Nat} {s b a c : Bool}

theorem waiting (h : Loaded x r p a c) (z : Contact x r p T s b) (t : Nat) (ht : t ≤ T) :
    Strip (frame x t) (r-392) 392 (field (stamp p a+t)) := by
  induction t with
  | zero => rw [Ruler.origin]; exact h.1
  | succ t ih =>
    have f := clock (stamp p a+t)
    have w : Strip (frame x t) r 2 (pair (stamp p a+t)) := by
      have e : (stamp p a+t)%34 = (p+t)%34 := by unfold stamp; omega
      rw [pair,e]
      exact z.1 t (by omega)
    have q := HiddenTile.Pace.join (l:=392) (ih (by omega)) w f.1
    rw [← Nat.add_assoc]
    exact q.next.trim (by decide) f.2.2.2.2

theorem waiting_quiet (h : Loaded x r p a c) (z : Contact x r p T s b) (t : Nat) (ht : t ≤ T) :
    Quiet (frame x t) (r-392) (odd (p+t)) := by
  have f := clock (stamp p a+t)
  apply cold_sound (z:=(392,field (stamp p a+t))) _ (waiting h z _ ht)
  dsimp only
  rw [cold,decide_eq_true_eq, f.2.1]
  refine ⟨show 2 ≤ 392 by decide,?_,?_⟩
  · unfold odd stamp
    rw [show (p+34*(!a).toNat+t)%2=(p+t)%2 by omega]
  · rw [← f.2.1]
    exact f.2.2.1

theorem entry (h : Loaded x r p a c) (z : Contact x r p T s b) :
    Strip (frame x T) (r-392) 426 (head s (b ^^ !a)) := by
  have k := HiddenTile.Pace.join (l:=392) (waiting h z T (by omega)) z.2.1
      (clock (stamp p a+T)).1
  have eq : (stamp p a + T)%68 = (phase s + 34*(b ^^ !a).toNat)%68 := by
    have u := z.2.2
    cases a <;> cases b <;> simp only [stamp, Bool.not_false, Bool.not_true, Bool.true_xor,
      Bool.false_xor, Bool.toNat_true, Bool.toNat_false] at u ⊢ <;> omega
  unfold head
  simp only [field, eq] at k ⊢
  exact k

theorem control (h : Loaded x r p a c) (z : Contact x r p T s b) :
    (∀ t < T+306, Quiet (frame x t) (r-392) (odd (p+t))) ∧
    Quiet (frame x (T+306)) (r-392) (s && (b ^^ !a)) := by
  have start : Holds [(426,head s (b ^^ !a))] (frame (frame x T) 0) (r-392) := by
    rw [Ruler.origin]
    exact ⟨_,List.mem_cons_self,entry h z⟩
  have f := signal_sound (transfer_table s (b ^^ !a)) start
  constructor
  · intro t ht
    by_cases q : t<T
    · exact waiting_quiet h z t (by omega)
    have g := f.1 (t-T) (by omega) (by omega)
    have even : (p+T)%2=0 := by
      have u := z.2.2
      rw [← Nat.mod_mod_of_dvd (p+T) (show 2 ∣ 68 by decide), u]
      cases s <;> cases b <;> rfl
    rw [← Ruler.add, show T+(t-T)=t by omega, show (t-T)%2=(p+t)%2 by omega] at g
    exact g
  · rw [Ruler.add]
    exact f.2.1

theorem fired (h : Loaded x r p a c) (z : Contact x r p T s b)
    (e : (s && (b ^^ !a)) = true) : Pulse (frame x (T+306)) (r-392) := by
  have start : Holds [(426,head s (b ^^ !a))] (frame (frame x T) 0) (r-392) := by
    rw [Ruler.origin]
    exact ⟨_,List.mem_cons_self,entry h z⟩
  rw [Ruler.add]
  exact (signal_sound (transfer_table s (b ^^ !a)) start).2.2 e


private theorem cycle (n : Nat) :
    (odd n ^^ true) = odd (n+1) ∧ (half n ^^ odd n) = half (n+1) := by
  have h : ∀ i : Fin 4, (odd i.val ^^ true) = odd (i.val+1) ∧
      (half i.val ^^ odd i.val) = half (i.val+1) := by decide
  have z := h ⟨n%4,by omega⟩
  dsimp only [odd,half] at z ⊢
  rw [Nat.mod_mod,show n%4%2=n%2 by omega,show (n%4+1)%4=(n+1)%4 by omega,
    show (n%4+1)%2=(n+1)%2 by omega] at z
  exact z

/-- The two target rays follow a short clock until the write. -/
theorem before (h : Loaded x r p a c) (z : Contact x r p T s b)
    (t : Nat) (ht : t ≤ T+306) :
    frame x t (r-393) = odd (p+t) ∧ frame x t (r-394) = (c ^^ half (p+t)) := by
  induction t with
  | zero => rw [Ruler.origin]; exact h.2
  | succ t ih =>
    have prior := ih (by omega)
    have on := (control h z).1 t (by omega)
    have f := cycle (p+t)
    rw [← Nat.add_assoc, HiddenTile.advance,HiddenTile.advance,localRule,localRule,
      show r-393+2=r-392+1 by omega, show r-393+1=r-392 by omega,
      show r-394+1=r-393 by omega, show r-394+2=r-392 by omega,prior.1,prior.2,
      on.2,on.1,Bool.or_self,Bool.xor_assoc]
    exact ⟨f.1,congrArg (fun d => c ^^ d) f.2⟩

theorem latch (h : Loaded x r p a c) (z : Contact x r p T s b) :
    let y := frame x (T+306)
    y (r-394) = (c ^^ s ^^ b) ∧ y (r-393) = false ∧ y (r-392) = (s && (b ^^ !a)) := by
  have v := before h z (T+306) (Nat.le_refl _)
  have c0 : odd (p+(T+306)) = false ∧ half (p+(T+306)) = (s ^^ b) := by
    unfold odd half
    rw [← Nat.add_assoc, Nat.add_mod (p+T) 306 2, Nat.add_mod (p+T) 306 4,
      ← Nat.mod_mod_of_dvd (p+T) (show 2 ∣ 68 by decide),
      ← Nat.mod_mod_of_dvd (p+T) (show 4 ∣ 68 by decide), z.2.2]
    cases s <;> cases b <;> decide
  dsimp only
  rw [v.1,v.2,c0.1,c0.2,Bool.xor_assoc]
  exact ⟨rfl,rfl,(control h z).2.1⟩

/-- The generated pulse s selects a local phase bit a or the delay bit b.
The chosen bit toggles c. No data from the remaining row are used. -/
theorem write (h : Loaded x r p a c) (z : Contact x r p T s b) :
    frame x (T+307) (r-394) = (c ^^ (if s then a else b)) := by
  have f := latch h z
  rw [show T+307 = T+306+1 by omega,HiddenTile.advance,localRule,
    show r-394+1=r-393 by omega, show r-394+2=r-392 by omega,f.1,f.2.1,f.2.2]
  cases s <;> cases a <;> cases b <;> cases c <;> rfl

end Rule30.ClockSelector
