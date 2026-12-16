import Rule30.CouplerVerticalDuo

/-! On a fresh diagnostic copy, independently overwrite the two taps
at the launch row. Retain every earlier receiver bit. All sixteen
original/trial pairs implement the new truth table. -/
namespace Rule30.Coupler.Vertical
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Copper QueueVeto.Contact

variable (q : Loop.Setup) (a b : Bool)

def trial (u v : Bool) :=
  let x := Duo.start q a b
  let T := Loop.span q
  diagnostic x T (Duo.retarget (run x T) u v)

private theorem unchanged (u v : Bool) (t : Nat) (l : t≤Loop.span q) :
    trial q a b u v t=run (Duo.start q a b) t (-30) := by
  simp only [trial,diagnostic,if_pos l]

private theorem after (u v : Bool) (t : Nat) (s : Loop.span q≤t)
    (l : t≤Loop.span q+238) :
    trial q a b u v t=run (Duo.start q u v) t (-30) := by
  let k := t-Loop.span q
  have e : trial q a b u v t=
      run (Duo.retarget (run (Duo.start q a b) (Loop.span q)) u v) k (-30) := by
    rw [trial,diagnostic]
    split
    · rw [show k=0 by unfold k;omega,run,Duo.retarget,if_neg (by decide),
        if_neg (by decide),show t=Loop.span q by omega]
    rfl
  rw [e,show t=Loop.span q+k by unfold k;omega,Duo.launched _ _ _ _ _ (by unfold k;omega)]
  exact light_cone fun i h _ => Duo.trial q a b u v i (by unfold k at h;omega)

private theorem clock (i : Nat) (l : i<143) :
    run (Duo.start q a b) (Loop.span q+i) (-30)=ground (4+i) 30 := by
  rw [Duo.launched q a b _ _ (by omega)]
  by_cases h : Duo.active a b
  · have z := Duo.blast (Duo.ready q.k a b) h
    exact onClock z.1 z.2 i l
  obtain ⟨rfl,rfl⟩ := Duo.negative h
  have z := Duo.ready q.k true true
  exact Ancestry.wall z.1 (t:=i) (fun j _ => by simpa using Duo.shut z 0 j) 30

private theorem recent (u v : Bool) (t : Nat) (h : observed (trial q a b u v) t) :
    Loop.span q+115≤t := by
  by_cases r : t≤Loop.span q
  · have g : fires (Duo.start q a b) t :=
      ⟨h.1,fun i l => by
        have e := h.2 i l
        rwa [unchanged _ _ _ _ _ _ (by have := h.1;omega)] at e⟩
    by_cases s : Duo.active a b
    · exact False.elim ((duoOn q a b s).2 t (by omega) g)
    exact False.elim (s ((duoResponse q a b).mp ⟨_,g⟩))
  apply Nat.le_of_not_gt
  intro l
  have z (j : Nat) (p : 114≤j) (k : j<116) :
      ground (4+(t-115+j-Loop.span q)) 30=true := by
    have d := h.1
    have g := h.2 j k
    rw [after _ _ _ _ _ _ (by omega) (by omega),
      show t-115+j=Loop.span q+(t-115+j-Loop.span q) by omega,clock _ _ _ _ (by omega)] at g
    rw [g]
    rcases show j=114 ∨ j=115 by omega with rfl|rfl <;> decide +kernel
  let p := 4+(t-115+114-Loop.span q)
  have m : ground p 30=true := z 114 (by decide) (by decide)
  have n : ground (p+1) 30=true := by
    rw [show p+1=4+(t-115+115-Loop.span q) by have := h.1;unfold p;omega]
    exact z 115 (by decide) (by decide)
  have e : ∀ i : Fin 13, ground i.val 30=true → ground (i.val+1) 30=false :=
    by decide +kernel
  have g := e ⟨p%13,by omega⟩
  simp only [ground,field,Nat.mod_mod,show (p%13+1)%13=(p+1)%13 by omega] at g
  exact Bool.false_ne_true ((g m).symm.trans n)

theorem recheck (u v : Bool) (t : Nat) (l : t≤Loop.span q+238) :
    observed (trial q a b u v) t ↔ fires (Duo.start q u v) t := by
  by_cases h : Loop.span q+115≤t
  · rw [←genuine]
    unfold observed
    apply and_congr_right; intro _
    apply forall_congr';intro i;apply forall_congr';intro p
    rw [after _ _ _ _ _ _ (by omega) (by omega)]
  apply iff_of_false (fun g => h (recent q a b u v t g))
  intro g
  have s := (duoResponse q u v).mp ⟨_,g⟩
  exact (duoOn q u v s).2 t (by omega) g

theorem nand (u v : Bool) (t : Nat) (l : t≤Loop.span q+206) :
    observed (trial q a b u v) t ↔ t=Loop.span q+206 ∧ Duo.active u v := by
  rw [recheck _ _ _ _ _ _ (by omega)]
  constructor
  · intro g
    have h := (duoResponse q u v).mp ⟨_,g⟩
    exact ⟨Nat.le_antisymm l (Nat.le_of_not_gt fun b => (duoOn q u v h).2 _ b g),h⟩
  rintro ⟨rfl,g⟩
  exact (duoOn q u v g).1

theorem inhibited (t : Nat) (l : t≤Loop.span q+238) :
    ¬observed (trial q a b true true) t := by
  rw [recheck _ _ _ _ _ _ l]
  exact duoOff q _

end Rule30.Coupler.Vertical
