import Rule30.QuickStopChimeClock
import Rule30.QuickStopChimeCut

/-! Change the writer, the generated pair, or both. The eight
diagnostic paths include the ordinary unedited path. The only
possible edits are at tick 6 site 77 and tick 106 sites 176 and 172. -/
namespace Rule30.Quick.Stop.Free.Port.Chime
open Port.Queue (driveFrom)

abbrev Digits := Bool × Bool
def both : Digits := (true,true)
def received (w : Bool) : Digits := (!w,true)
def writerMask (w : Bool) := if w then 2^76 else 0
def pairMask (w : Bool) (q : Digits) :=
  (if q.1=(!w) then 0 else 2^175) ||| (if q.2 then 0 else 2^171)
def firstRow (w : Bool) := restart (start true) 6 (writerMask w) 11
def before (w : Bool) := run (firstRow w) 95
def history (w : Bool) (q : Digits) (t : Nat) :=
  if t<11 then restart (start true) 6 (writerMask w) t
  else restart (firstRow w) 95 (pairMask w q) (t-11)
def middle (w : Bool) (q : Digits) := restart (firstRow w) 95 (pairMask w q) 99
def firstWord (w : Bool) := after (load true) 6 (writerMask w) 11
def middleWord (w : Bool) (q : Digits) := after (firstWord w) 95 (pairMask w q) 99

variable (w : Bool) (q : Digits)

theorem natural (x : Row) (d t : Nat) : restart x d 0 t=run x t := by
  rw [restart]
  split
  · rfl
  rw [noEdit,←run_add,Nat.add_sub_of_le (by omega)]

theorem ordinary (t : Nat) : history false both t=run (start true) t := by
  rw [history,firstRow,show writerMask false=0 from rfl,
    show pairMask false both=0 from rfl,natural,natural,natural]
  split
  · rfl
  rw [←run_add,Nat.add_sub_of_le (by omega)]

theorem original (t : Nat) (l : t<6) : history w q t=run (start true) t := by
  rw [history,if_pos (by omega),restart,if_pos l]

theorem writerAt (t : Nat) (l : 6≤t) (h : t<106) :
    history w q t=run (modify (run (start true) 6) (writerMask w)) (t-6) := by
  rw [history]
  split
  · exact offset _ l
  rw [restart,if_pos (by omega),firstRow,offset _ (by decide),←run_add]
  rw [show 11-6+(t-11)=t-6 by omega]

theorem pairAt (t : Nat) (l : 106≤t) :
    history w q t=run (modify (before w) (pairMask w q)) (t-106) := by
  rw [history,if_neg (by omega),offset _ (by omega),Nat.sub_sub]
  rfl

theorem future (u : Nat) : history w q (110+u)=run (middle w q) u := by
  rw [pairAt _ _ _ (by omega),middle,offset _ (by decide),←run_add,
    show 110+u-106=99-95+u by omega]
  rfl

theorem writerCheck :
    Primed (firstRow w) ∧ (∀ n,Upper (firstRow w) n (firstWord w)) ∧
    (∀ t<11,restart (start true) 6 (writerMask w) t 3=idle t) := by
  have h := (ready true).path (w:=27) (k:=1) (east _ _) (by decide) (by decide +kernel)
  have g (n : Nat) := transfer (ready true) (n:=n) (east _ _) h.2.2 (d:=6)
      (mask:=writerMask w) (by decide) (by cases w <;> decide)
  exact ⟨(g 0).1,fun n => (g n).2.1,(g 0).2.2⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem nine : ∀ j<9,issued (firstRow w) j=false :=
  ((writerCheck w).1.path (w:=27) ((writerCheck w).2.1 _) (by decide)
    (by cases w <;> decide +kernel)).2.2

theorem bits : ((before w) 176,(before w) 172)=received w := by
  have u := lookBack (writerCheck w).1 (n:=176) (t:=95) ((writerCheck w).2.1 _)
      (nine w) (by decide)
  have a : before w 176=(driveFrom (firstWord w) 0 95).testBit 175 := u 175 (by decide)
  have b : before w 172=(driveFrom (firstWord w) 0 95).testBit 171 := u 171 (by decide)
  rw [a,b]
  cases w <;> decide +kernel

theorem pairData : (history w q 106 176,history w q 106 172)=q := by
  rw [pairAt _ _ _ (by decide),show 106-106=0 by decide,run,modify,modify,
    if_neg (by decide),if_neg (by decide),
    show before w 176=(!w) from congrArg Prod.fst (bits w),
    show before w 172=true from congrArg Prod.snd (bits w)]
  rcases q with ⟨a,b⟩
  cases w <;> cases a <;> cases b <;> decide +kernel

theorem outside (i : Int) (h : i≠176) (g : i≠172) :
    history w q 106 i=before w i := by
  rw [pairAt _ _ _ (by decide),show 106-106=0 by decide,run,modify]
  split
  · rfl
  rw [pairMask,Nat.testBit_or]
  have x : (175:Nat)≠(i-1).toNat := by omega
  have y : (171:Nat)≠(i-1).toNat := by omega
  split <;> split <;> simp only [Nat.testBit_two_pow,decide_eq_false x,decide_eq_false y,Nat.zero_testBit,Bool.or_false,Bool.xor_false]

theorem joined :
    Primed (middle w q) ∧ (∀ n,Upper (middle w q) n (middleWord w q)) ∧
    ∀ t<110,history w q t 3=idle t := by
  have e : pairMask w q % 2^(20+11*9-95)=0 := by
    rcases q with ⟨a,b⟩
    cases w <;> cases a <;> cases b <;> decide
  have g (n : Nat) := transfer (writerCheck w).1 (n:=n) ((writerCheck w).2.1 _)
      (nine w) (d:=95) (mask:=pairMask w q) (by decide) e
  refine ⟨(g 0).1,fun n => (g n).2.1,?_⟩
  intro t l
  rw [history]
  split
  · exact (writerCheck w).2.2 t (by omega)
  rw [(g 0).2.2 _ (by omega),idle,idle,show (t-11)%11=t%11 by omega]

end Rule30.Quick.Stop.Free.Port.Chime
