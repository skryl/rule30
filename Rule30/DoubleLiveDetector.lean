import Rule30.DoubleLiveGate
import Rule30.Simulation

/-!
The next pair of beads is still in the left input at the instant of
comparison. At distance 62 the intervening high samples expose the
next X bead. When it is absent the same holds for Y at distance 64.
Thus four fixed sites give an exact alarm. The unused sites between
the four are determined as well, yielding a single literal detector.
-/
namespace Rule30.Double.Live

/-- On an otherwise high interval, the last bit is available at a
single site of the initial row. No condition on either endpoint. -/
theorem west_gap (a : Train) (i t : Nat) (large : 2≤i)
    (h : ∀ k, 0<k → k<i → a (t+k)=true) :
    west a i t=(a (t+i) ^^ decide (i%2=1)) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    by_cases short : i<4
    · rcases show i=2 ∨ i=3 by omega with rfl|rfl
      · simp only [west,h 1 (by decide) (by decide),Nat.add_assoc]
        cases a t <;> cases a (t+2) <;> rfl
      simp only [west,Nat.add_assoc,show 1+1=2 by decide,
        h 1 (by decide) (by decide),h 2 (by decide) (by decide)]
      cases a t <;> cases a (t+3) <;> rfl
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    have e := ih (j+1) (by omega) (t+1) (by omega)
      (fun k l s => by rw [Nat.add_assoc];exact h _ (by omega) (by omega))
    have f := ih (j+1) (by omega) t (by omega) (fun k l s => h k l (by omega))
    have g := ih j (by omega) t (by omega) (fun k l s => h k l (by omega))
    rw [west,e,f,g,h j (by omega) (by omega),h (j+1) (by omega) (by omega),
      show t+1+(j+1)=t+(j+2) by omega]
    by_cases z : j%2=1
    · rw [decide_eq_true z,decide_eq_true (show (j+2)%2=1 by omega),
        decide_eq_false (show ¬(j+1)%2=1 by omega)]
      cases a (t+(j+2)) <;> rfl
    rw [decide_eq_false z,decide_eq_false (show ¬(j+2)%2=1 by omega),
      decide_eq_true (show (j+1)%2=1 by omega)]
    cases a (t+(j+2)) <;> rfl

/-- The only sites that need to be inspected. -/
def probe (y : Bool) (x : Row) :=
  x 0=false ∧ x 2=false ∧ x (-62)=true ∧ x (-64)=(!y)

private def bit (y : Bool) (i : Nat) :=
  if i=0 then !y else decide (i=63 ∨ (i≤62 ∧ i%2=0))

def detector (y : Bool) : Detector :=
  ⟨-64,List.ofFn (fun i : Fin 67 => bit y i.val),by simp⟩

private theorem pattern_iff (y : Bool) (x : Row) :
    (detector y).fires x ↔ ∀ i : Nat, i<67 → x (-64+i)=bit y i := by
  constructor
  · intro h i l
    have e := h ⟨i,by simpa only [detector,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using l⟩
    simpa only [detector,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using e
  intro h i
  have e := h i.val (by simpa only [detector,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using i.isLt)
  simpa only [detector,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using e

theorem detector_probe {x : Row} {y : Bool} (h : (detector y).fires x) : probe y x := by
  rw [pattern_iff] at h
  exact ⟨h 64 (by decide),h 66 (by decide),h 2 (by decide),h 0 (by decide)⟩

variable {x : Row} {b c : Train}

theorem Fits.next_b (h : Fits x b c) (n : Nat) :
    run x (64*n+59) (-62)=(!b (n+1)) := by
  have a := h.west_at (64*n+59) 62
  rw [west_gap _ _ _ (by decide) (fun k l s => level_high _ _ (by omega) (by omega)),
    show 64*n+59+62=64*(n+1)+57 by omega,level_b] at a
  exact a.trans (Bool.xor_false _)

private theorem blanks (n : Nat) (absent : b (n+1)=false) (k : Nat)
    (l : 0<k) (u : k<64) : level b c (64*n+59+k)=true := by
  by_cases e : k=62
  · rw [show 64*n+59+k=64*(n+1)+57 by omega,level_b,absent];rfl
  exact level_high _ _ (by omega) (by omega)

theorem Fits.next_c (h : Fits x b c) (n : Nat) (absent : b (n+1)=false) :
    run x (64*n+59) (-64)=(!c (n+1)) := by
  have a := h.west_at (64*n+59) 64
  rw [west_gap _ _ _ (by decide) (blanks n absent),
    show 64*n+59+64=64*(n+1)+59 by omega,level_c] at a
  exact a.trans (Bool.xor_false _)

theorem Fits.probe_iff (h : Fits x b c) (y : Bool) (t : Nat) :
    probe y (run x t) ↔
      ∃ n, t=64*n+59 ∧ b n=true ∧ c n=true ∧ b (n+1)=false ∧ c (n+1)=y := by
  constructor
  · rintro ⟨a,d,e,f⟩
    obtain ⟨n,rfl,p,q⟩ := (h.both t).mp ⟨a,d⟩
    rw [h.next_b] at e
    have g : b (n+1)=false := by simpa using e
    rw [h.next_c n g] at f
    exact ⟨n,rfl,p,q,g,by simpa using f⟩
  rintro ⟨n,rfl,p,q,g,r⟩
  obtain ⟨a,d⟩ := (h.both _).mpr ⟨n,rfl,p,q⟩
  exact ⟨a,d,by rw [h.next_b,g];rfl,by rw [h.next_c n g,r]⟩

/-- Check every tick on an arbitrary pair of raw input streams. -/
theorem Fits.event (h : Fits x b c) (y : Bool) (t : Nat) :
    (detector y).fires (run x t) ↔
      ∃ n, t=64*n+59 ∧ b n=true ∧ c n=true ∧ b (n+1)=false ∧ c (n+1)=y := by
  constructor
  · exact fun a => (h.probe_iff y t).mp (detector_probe a)
  rintro ⟨n,rfl,p,q,g,r⟩
  rw [pattern_iff]
  intro j hj
  by_cases z : j=0
  · subst j
    exact (h.next_c n g).trans (congrArg Bool.not r)
  by_cases l : j<63
  · let i := 64-j
    rw [show (-64:Int)+↑j= -↑i by unfold i;omega,h.west_at,
      west_gap _ _ _ (by unfold i;omega)
        (fun k a u => blanks n g k a (by unfold i at u;omega)),
      blanks n g i (by unfold i;omega) (by unfold i;omega),bit,if_neg z]
    by_cases e : j%2=0
    · rw [decide_eq_false (show ¬i%2=1 by unfold i;omega),decide_eq_true (by omega)];rfl
    rw [decide_eq_true (show i%2=1 by unfold i;omega),decide_eq_false (by omega)];rfl
  obtain ⟨_,_,a,d,e⟩ := h.heads n
  rw [q] at a
  rw [p] at e
  rcases show j=63 ∨ j=64 ∨ j=65 ∨ j=66 by omega with rfl|rfl|rfl|rfl
  · have u := h.west_at (64*n+59) 1
    rw [west,level_c,q,level_high _ _ (by omega) (by omega)] at u
    exact u
  · exact a
  · exact d
  exact e

end Rule30.Double.Live
