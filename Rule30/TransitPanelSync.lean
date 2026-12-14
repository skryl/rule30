import Rule30.TransitPanelWall
import Rule30.TransitSync

/-!
Every row with a leftmost one fits the extended strip after 705,024
ticks. Each additional column needs at most one full 16-phase cycle.
-/
namespace Rule30.Transit.Panel
open Plan.Packed (ones_bit)
open Center (Edge)

def Fit (x : Row) (a : Int) (t p n : Nat) :=
  ∀ i<n, run x t (a-t+i)=(wall p).testBit i

variable {x : Row} {a : Int} {t p n i : Nat}

theorem wall_mod (p : Nat) : wall (p%16)=wall p := by simp [wall]

theorem next (p : Nat) : advance (wall p)=wall (p+1) := by
  rw [wall,wall,← cycle,← Nat.mod_add_mod]
  rcases Nat.lt_or_eq_of_le (show p%16+1≤16 by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]
  rw [show (p%16).succ=16 by omega,h,checked.1];rfl

theorem compat (p : Nat) (hi : i<Sync.width) :
    (wall p).testBit i=(Sync.wall p).testBit i := by
  have h := congrArg (fun w : Nat => w.testBit i) (checked.2.2 ⟨p%16,by omega⟩)
  simpa only [Nat.testBit_and,wall_mod,Sync.wall_mod,ones_bit,decide_eq_true hi,
    Bool.and_true] using h

theorem column (p : Nat) (hi : i+2<width) :
    (wall (p+1)).testBit (i+2)=
      localRule ((wall p).testBit i) ((wall p).testBit (i+1)) ((wall p).testBit (i+2)) := by
  simp [← next p,advance,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,hi,localRule]

private theorem lit (h : (lights n).testBit i=true) :
    ∃ s, s<n ∧ (wall s).testBit i=true := by
  induction n with
  | zero => simp [lights] at h
  | succ n ih =>
    rw [lights,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with l|r
    · obtain ⟨s,u,v⟩ := ih l
      exact ⟨s,by omega,v⟩
    exact ⟨n,by omega,r⟩

theorem force (p : Nat) (lo : 6143≤i) (hi : i<width) :
    ∃ d, d<16 ∧ (wall (p+d)).testBit i=true := by
  have q := congrArg (fun w : Nat => w.testBit i) checked.2.1
  simp only [Nat.testBit_or,ones_bit,decide_eq_true hi,decide_eq_false (Nat.not_lt.mpr lo),
    Bool.or_false] at q
  obtain ⟨s,u,v⟩ := lit q
  let d := (s+16-p%16)%16
  have h : (p+d)%16=s%16 := by unfold d;omega
  exact ⟨d,by omega,by rwa [wall,h]⟩

private theorem Fit.upgrade (h : Fit x a t p n) (e : Edge x a) (lt : i<width)
    (le : i≤n) (s : i<n ∨ (wall p).testBit (i-1)=true) :
    run x (t+1) (a-↑(t+1:Nat)+i) = (wall (p+1)).testBit i := by
  match i with
  | 0 =>
    rw [compat _ (by decide),Sync.high]
    simpa using (e.after (t+1)).1
  | 1 =>
    rw [compat _ (by decide),Sync.one,run,step,localRule,
      (e.after t).2 (a-↑(t+1:Nat)+↑(1:Nat)-1) (by omega),
      show a-↑(t+1:Nat)+↑(1:Nat)=a-t by omega,(e.after t).1]
    simp
  | i+2 =>
    rw [column _ lt,run,step,localRule,localRule,
      show a-↑(t+1:Nat)+↑(i+2:Nat)-1=a-t+i by omega,h _ (by omega),
      show a-↑(t+1:Nat)+↑(i+2:Nat)=a-t+↑(i+1:Nat) by omega,
      show a-t+↑(i+1:Nat)+1=a-t+↑(i+2:Nat) by omega,h _ (by omega : i+1<n)]
    rcases s with v|u
    · rw [h _ v]
    rw [show i+2-1=i+1 by omega] at u
    simp only [u,Bool.true_or]

theorem Fit.after (h : Fit x a t p n) (e : Edge x a) (b : n≤width) (d : Nat) :
    Fit x a (t+d) (p+d) n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact fun _ lt => ih.upgrade e (by omega) (by omega) (.inl lt)

private theorem Fit.extend (h : Fit x a t p (n+1)) (e : Edge x a)
    (lo : 6143≤n) (hi : n+2≤width) :
    ∃ q, Fit x a (t+16) q (n+2) := by
  obtain ⟨d,u,v⟩ := force p lo (by omega : n<width)
  have g : Fit x a (t+d+1) (p+d+1) (n+2) := by
    intro i lt
    apply (h.after e (by omega) d).upgrade e (by omega) (by omega)
    by_cases k : i=n+1
    · right;simpa only [k,Nat.add_sub_cancel] using v
    left;omega
  have z := g.after e hi (16-(d+1))
  rw [show t+d+1+(16-(d+1))=t+16 by omega] at z
  exact ⟨_,z⟩

private theorem align (e : Edge x a) (hi : n+6144≤width) :
    ∃ p, Fit x a (16*(n+6144)) p (n+6144) := by
  induction n with
  | zero =>
    obtain ⟨p,h⟩ := Sync.synchronized e (Nat.le_refl _)
    exact ⟨p,fun i hi => (h _ hi).trans (compat _ hi).symm⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    change Fit x a _ p (n+6143+1) at h
    rw [show 16*(n+1+6144)=16*(n+6144)+16 by omega,
      show n+1+6144=n+6143+2 by omega]
    exact h.extend e (by omega) (by omega)

theorem synchronized (e : Edge x a) (b : 705024≤t) :
    ∃ p, Fit x a t p width := by
  obtain ⟨p,h⟩ := align (n:=37920) e (by decide)
  have q := h.after e (by decide) (t-705024)
  rw [show 16*(37920+6144)+(t-705024)=t by omega] at q
  exact ⟨_,q⟩

end Rule30.Transit.Panel
