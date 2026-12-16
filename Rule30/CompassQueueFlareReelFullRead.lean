import Rule30.CompassQueueFlareReelFullBank

/-! A width- and contact-calibrated observer reconstructs every source state. It reads a current raw row for the first four contacts per input symbol and retains only the count of live pairs thereafter. Every subsequent head is the literal bit at site 9. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def vector (f : Nat → Row) (n j : Nat) := bank (f (tick n j)) n (tick n j)
def count (f : Nat → Row) (n : Nat) := (vector f n n).count true
def current (f : Nat → Row) (n j : Nat) :=
  let w := vector f n j
  let k := n+w.length
  let p := advance false n
  if j≤k then patch p w (j-n)
  else if p then patch true (output p w) (j-k)
  else loop (w.count true) (j-k)

def reader (f : Nat → Row) (n j : Nat) :=
  if j≤n then patch false (taps f n j) j
  else if j≤4*n then current f n j
  else if f (tick n j) 9 then high (live (count f n)).tail
  else low (live (count f n))

variable {v : Word} {n i j t : Nat}

theorem late (a : liveAt v j) (g : 4*v.length<j) : running v := by
  by_cases e : running v
  · exact e
  have := bound_time a e
  have := safe_bound v
  omega

theorem late_state (e : running v) (g : 4*v.length<j) :
    atStep v j=loop (tally v) j := by
  have b := safe_bound v
  have k : countAt v<j := by unfold bound at b;omega
  have p : countAt v%2=0 := by
    have s := e.1
    simp only [odd,advance,Bool.false_xor,decide_eq_false_iff_not] at s
    rw [countAt,fresh,written_length]
    omega
  have h := forever e (j-countAt v)
  rw [Nat.add_sub_of_le (by omega)] at h
  rw [h,loop,loop,show (j-countAt v)%2=j%2 by omega]

theorem late_head (e : running v) (g : 4*v.length<j) :
    run (layout v) (tick v.length j) 9=decide (j%2=1) := by
  rw [protected_region e _ (by decide),tick,if_neg (by omega)]
  by_cases l : j%2=1
  · rw [decide_eq_true l,same (j:=38+9+39*51) (by unfold due date;omega)];decide
  rw [decide_eq_false l,same (j:=38+9+39*50) (by unfold due date;omega)];decide

theorem ones (w : Word) : (written w).count true=w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (false::b::written w).count true=_
    simp [List.count_cons,ih]

theorem observed (a : liveAt v j) : reader (run (layout v)) v.length j=atStep v j := by
  rw [reader]
  split
  · rename_i e
    rw [sampled (by omega),display a,unpack,if_pos e]
  rename_i c
  split
  · rename_i h
    rw [display a,unpack,if_neg c,current,vector,queue (by omega) h]
    have g : output (advance false v.length) (fresh v)=survivors v := by
      rw [output,fresh,generated];rfl
    have q : (fresh v).count true=tally v := ones _
    rw [g,q]
    rfl
  rename_i h
  have g : 4*v.length<j := by omega
  have e := late a g
  have vpos : 0<v.length := by
    have z : 0<tally v := List.count_pos_iff.mpr e.2
    have q := sparse v
    omega
  have q : (fresh v).count true=tally v := ones _
  rw [late_state e g,loop,late_head e g,count,vector,queue vpos (by omega),q]
  by_cases z : j%2=1
  · rw [decide_eq_true z,if_pos rfl,if_neg (by omega)]
  rw [decide_eq_false z,if_neg (by decide),if_pos (by omega)]

theorem original_head (h : j<v.length) :
    let t := tick v.length j
    (atStep v j).tape.head?=some (run (layout v) t (port v.length j+↑t)) := by
  dsimp only
  rw [raw h (by omega)]
  change (move (state false v) j).tape.head?=_
  rw [inside false (by omega),patch,List.drop_eq_getElem_cons h]
  unfold state
  split <;> rfl

theorem productive_head (a : liveAt v j) (g : 4*v.length<j) :
    (atStep v j).tape.head?=some (run (layout v) (tick v.length j) 9) := by
  have e := late a g
  have h : 0<tally v := List.count_pos_iff.mpr e.2
  obtain ⟨n,s⟩ : ∃n,tally v=n+1 := ⟨tally v-1,by omega⟩
  rw [late_state e g,loop,late_head e g,s,live]
  split
  · rw [decide_eq_false (by omega)];rfl
  rw [decide_eq_true (by omega)];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
