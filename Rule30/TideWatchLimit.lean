import Rule30.TideWatchAlarm

/-! The first three regenerated heads are the last responsive
ones on this installation. Even infinitely many single-site
interventions at the later unmodified command positions are hidden. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode)

def moment (k : Nat) := Repeat.date true k
def address (k : Nat) := (clock true).tap (k+1)+↑(moment k)

theorem lower (j : Nat) : -2*↑(2^j:Nat)-143≤(clock true).tap j := by
  let t := 2^j
  let r := inspect (-88) t
  let i := (r+2*↑t)%143-2*↑t-143
  have e : r+2*↑t<0 := by have := deep (-88) t;unfold r;omega
  have l : i+2*↑t<0 := by unfold i;omega
  have q : (i-r)%143=0 := by unfold i;omega
  have nonneg : 0≤(↑t:Int) := Int.ofNat_nonneg _
  have b := (known true).1
  have bad := (western true).changed j
  change frame (row true) t r≠row true r at bad
  have h : frame (row true) t i≠row true i := by
    rw [frame,b.below t _ (by omega),b _ (by omega)]
    rw [frame,b.below t _ (by omega),b _ (by omega)] at bad
    rw [Flare.same (i:=135+(i+↑t-0)+39*↑t) (j:=135+(r+↑t-0)+39*↑t) (by omega),
      Flare.same (i:=135+(i-0)) (j:=135+(r-0)) (by omega)]
    exact bad
  have w : i≤(clock true).tap j := by
    apply Classical.byContradiction
    intro p
    have a := ((clock true).change j).2 i (by omega)
    rw [position] at a
    exact h a
  unfold i t at w
  omega

theorem four : address 4=159 ∧ moment 4=135 := by
  have g : (clock true).tap 5=6+↑(18:Nat) :=
    (clock true).locate ((top true).higher 18) _
      (by rw [show (clock true).P=1 by rfl];decide +kernel)
  rw [address,g,moment,Repeat.scale]
  decide +kernel

theorem five : address 5=302 ∧ moment 5=279 := by
  have g : (clock true).tap 6=6+↑(17:Nat) :=
    (clock true).locate ((top true).higher 17) _
      (by rw [show (clock true).P=1 by rfl];decide +kernel)
  rw [address,g,moment,Repeat.scale]
  decide +kernel

theorem distant (l : 6≤k) : 42≤address k ∧ 374<moment k := by
  have g := lower (k+1)
  rw [Nat.pow_succ] at g
  have p : 64≤2^k := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [address,moment,Repeat.scale]
  omega

def late (f g : Bool) : Plan := fun n =>
  if n=135 ∧ f then some 153 else if n=279 ∧ g then some 296 else none

theorem hidden (f g : Bool) :
    good (seed true) (late f g) 374 ∧ mode 374 (word (seed true) (late f g) 374)=true := by
  unfold good
  cases f <;> cases g <;> decide +kernel

def Beyond (p : Plan) :=
  ∀n i,p n=some i → ∃k,4≤k ∧ n=moment k ∧ 6+↑i=address k

theorem bounds (h : Beyond p) (e : p n=some d) :
    (n=135 ∧ d=153) ∨ (n=279 ∧ d=296) ∨ (374<n ∧ 36≤d) := by
  obtain ⟨k,l,rfl,v⟩ := h n d e
  by_cases f : k=4
  · subst k;have := four;omega
  by_cases g : k=5
  · subst k;have := five;omega
  have := distant (k:=k) (by omega)
  omega

theorem early (h : Beyond p) (l : n≤374) :
    p n=late (decide (p 135≠none)) (decide (p 279≠none)) n := by
  unfold late
  cases e : p n with
  | none =>
    split
    · rename_i f;rw [←f.1,e] at f;simp at f
    split
    · rename_i f;rw [←f.1,e] at f;simp at f
    rfl
  | some d =>
    rcases bounds h e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|v
    · simp [e]
    · simp [e]
    omega

theorem before (h : Beyond p) (l : n≤374) :
    word (seed true) p n=
      word (seed true) (late (decide (p 135≠none)) (decide (p 279≠none))) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,word,ih (by omega),early h l]

theorem cutoff (h : Beyond p) : ∀t,sensor (row true) p t=tone t := by
  obtain ⟨q,r⟩ := hidden (decide (p 135≠none)) (decide (p 279≠none))
  apply locked (d:=374)
  · intro n i e;have := bounds h e;omega
  · intro j
    rw [before h (by omega)]
    exact q j
  · rw [before h (by omega)];exact r
  intro n i l e
  have := bounds h e
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
