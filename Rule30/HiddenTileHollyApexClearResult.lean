import Rule30.HiddenTileHollyApexClearAlarm

/-! Under arbitrary physical clears the queue readout remains exact.
Whenever infinitely many enabled transmissions survive, every empty
queue is observed beyond every cutoff. Both quantified fault streams
and initial inputs come after the choice of exteriors. -/
namespace Rule30.TagRelay.Apex.Repeater.Clear
open HiddenTile.Ivy.Fifo (line)
open HiddenTile.Holly.Home.Sixteen (Nibble)

def Fair (m loss : Mask) := ∀b : Nat,∃k,b≤k ∧ live m loss k=true

variable {x : Row} {f : Feed} {m : Mask} {s : Script} {r : Active}

theorem data (g : Start x f m r) (loss : Mask) (k : Nat) :
    raw (trajectory x loss (length*k+662))=(here f (live m loss) r k).val ∧
    (trajectory x loss (length*k+662) (-641)=true ↔ (queue f r k).head?=some false) ∧
    readWord (f (k/13)) (k%13) (here f (live m loss) r k)=queue f r k := by
  have u := restored g loss k
  have a := displayState f (live m loss) r k
  rw [atTick _ _ _ (by decide),segment,if_neg (by omega),u.fields.2.2,u.fields.1,
    decide_eq_true_eq,a.2.2.2.2.1]
  exact ⟨rfl,Iff.rfl,a.2.1⟩

theorem finiteLoss (s : Script) (h : ∃k,permit s k=true) {loss : Mask}
    (l : ∃b,∀k,b≤k → loss k=false) : Fair (permit s) loss := by
  obtain ⟨b,w⟩ := l
  intro n
  obtain ⟨j,a,d⟩ := recurring s h (n+b+1)
  refine ⟨j,by omega,?_⟩
  cases j with
  | zero => omega
  | succ j => rw [live,d,w _ (by omega)];rfl

theorem ring (g : Start x (play s) (permit s) r) {loss : Mask}
    (h : Fair (permit s) loss) (b : Nat) :
    (∃t,b≤t ∧ heard x loss t) ↔ ∃k,line (source s) (tape r) k=[] := by
  constructor
  · rintro ⟨t,_,p⟩
    obtain ⟨k,_,u,_⟩ := (rolling g loss t).mp p
    exact ⟨k,(simulates (source s) (agrees s) r k).symm.trans u⟩
  rintro ⟨k,u⟩
  obtain ⟨j,l,w⟩ := h (k+b)
  rw [←simulates (source s) (agrees s)] at u
  exact ⟨length*j+2109,by unfold length;omega,
    (rolling g _ _).mpr ⟨j,rfl,remains u _ (by omega),w⟩⟩

theorem common (s : Script) :
    ∃e : Encoding,∀r : Active,∀loss : Mask,Fair (permit s) loss → ∀b : Nat,
      (∃t,b≤t ∧ heard (e.row (tape r)) loss t) ↔ ∃k,line (source s) (tape r) k=[] := by
  obtain ⟨e,g⟩ := installed s
  exact ⟨e,fun r _ => ring (g r)⟩

def allOpen : Script := {demo with gate := fun _ => true}
def burst (n : Nat) : Mask := fun k => decide (12≤k ∧ k<12+n)
def firstTime (n : Nat) := length*(13+n)+2109

theorem independent (g : Start x (play allOpen) (permit allOpen) r)
    (h : 1≤r.val ∧ r.val≤11) (loss : Mask) (t : Nat) : ¬heard x loss t := by
  rw [rolling g]
  rintro ⟨k,_,v,_⟩
  exact healthy _ h _ v

theorem missed (g : Start x (play allOpen) (permit allOpen) 0) (n k : Nat)
    (l : 12≤k) (u : k<12+n) :
    run (board x (burst n) k) 541271 175=true ∧
    fault (board x (burst n) k) 175=false ∧
    raw (trajectory x (burst n) (length*(k+1)+662))=13 ∧
    column x (burst n) (length*(k+1)+2115)=false := by
  have e : queue (play allOpen) 0 (k+1)=[] := (halts _).mpr (by omega)
  have a : live (permit allOpen) (burst n) (k+1)=false := by
    rw [live,burst,decide_eq_true ⟨l,u⟩];rfl
  have w := (saved _ _ _ _).mpr (And.intro e a)
  refine ⟨genuine g _ e rfl,rfl,?_,?_⟩
  · rw [(data g _ _).1,w];rfl
  apply Bool.eq_false_iff.mpr
  intro z
  have b := ((pulse g _ _).2.mp z).2
  rw [a] at b
  contradiction

theorem retry (g : Start x (play allOpen) (permit allOpen) 0) (n t : Nat) :
    heard x (burst n) t ↔ ∃k,t=length*k+2109 ∧ 13+n≤k := by
  rw [rolling g]
  apply exists_congr
  intro k
  have e : queue (play allOpen) 0 k=[] ↔ 13≤k := halts k
  rw [e]
  cases k with
  | zero => simp
  | succ k =>
    have h : permit allOpen (k+1)=true := rfl
    simp only [live,h,burst,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

theorem firstSuccess (g : Start x (play allOpen) (permit allOpen) 0) (n : Nat) :
    heard x (burst n) (firstTime n) ∧
    (∀t,t<firstTime n → ¬heard x (burst n) t) ∧
    flag (trajectory x (burst n) (length*(13+n)+662))=true ∧
    column x (burst n) (length*(13+n)+2115)=true := by
  have a := (retry g n _).mpr ⟨13+n,rfl,Nat.le_refl _⟩
  have h := ((within g (burst n) (13+n) (t:=2109) (by decide)).mp a).1
  refine ⟨a,?_,(pulse g _ _).1.mpr h,(pulse g _ _).2.mpr h⟩
  intro t l w
  obtain ⟨k,rfl,u⟩ := (retry g _ _).mp w
  unfold firstTime length at l
  omega

end Rule30.TagRelay.Apex.Repeater.Clear
