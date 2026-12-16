import Rule30.FlareBobbinSinglePacket

/-! Changing a generated head cell vetoes every parse with that head. Both interventions eliminate all empty parses at the original terminal visit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

def cut (n t e : Nat) := Copy.flip (run (u n false) t) (site (n+1)+↑e)
def edited (n t e : Nat) : Row := fun s => cut n t e (s+↑(29+t:Nat))

variable (n : Nat)

theorem changed {r : Nat} (h : (c n false).tap 7+↑(29+t:Nat)=site (n+1)+↑r) :
    Rightmost (edited n t r) ((c n false).row (29+t)) ((c n false).tap 7) := by
  have f (s : Int) : (c n false).row (29+t) s=run (u n false) t (s+↑(29+t:Nat)) := by
    rw [u,←run_add]
    exact physical n (initial false) s
  constructor
  · rw [edited,f,cut,Copy.flip,if_pos h]
    exact fun a => (Bool.not_eq_self _).mp a
  intro i l
  rw [edited,f,cut,Copy.flip,if_neg (by omega)]

theorem veto {v : Row}
    (a : Rightmost v ((c n false).row t) ((c n false).tap 7))
    (p : parse (c n false) v j s=true) :
    (55+t)%128=age j s%128 ∧ (55+t)%256≠age j s%256 := by
  let q := c n false
  have b : 8≤bits q j s := by
    unfold bits capacity
    rw [show q.E=55 by rfl]
    have f : 1≤Nat.log2 55 := (Nat.le_log2 (by decide)).mpr (by decide)
    omega
  let m := q.offset (age j s) (bits q j s)
  have w : ∀ i>q.tap (bits q j s),i≤q.d → v i=q.row m i := (q.band ..).mp p
  have d := q.decreasing (show 7<bits q j s by omega)
  have h (r : Nat) (l : r≤8) : q.matchesAt (q.row t) (q.row m) r=true ↔
      (55+t)%2^r=age j s%2^r := by
    rw [q.residue]
    have z : (q.E+m)%2^r=age j s%2^r := by
      unfold m
      rw [q.offset_age]
      obtain ⟨w,v⟩ := Nat.pow_dvd_pow 2 (show r≤bits q j s by omega)
      rw [v,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have f := ((q.residue ..).mp ((q.test m _ r).mpr z))
    rw [f,←q.residue]
    exact q.test t _ r
  constructor
  · apply (h 7 (by decide)).mp
    apply (q.band ..).mpr
    intro i g z
    exact (a.2 i g).symm.trans (w i (by omega) z)
  intro e
  have u := (q.band ..).mp ((h 8 (by decide)).mpr e)
  have l : q.tap 7≤q.d := by unfold Clock.tap;omega
  exact a.1 ((w _ d l).trans (u _ (q.decreasing (by decide)) l).symm)

theorem generatedCut (j : Nat) (q : Digit) (w : Tape) :
    ¬parse (c n false) (edited n 100 142) j ⟨q,3::w⟩=true := by
  have v := changed n (t:=100) (r:=142) (by rw [tap7];unfold site;omega)
  intro p
  obtain ⟨e,f⟩ := veto n v p
  have r : j<2 := by
    apply Nat.lt_of_not_ge;intro l
    have d : 64∣age j ⟨q,3::w⟩ := Nat.dvd_trans
      (Nat.pow_dvd_pow 2 (show 6≤3*j by omega)) (aligned ..)
    omega
  have b : j=1 := by
    by_cases z : j=0
    · subst j
      rw [age,size] at e
      omega
    omega
  subst j
  apply f
  have l := tagBound q
  simp only [age,size,value,List.cons_ne_nil,if_false,digits] at e ⊢
  rw [show digit 3=1 by decide] at e ⊢
  omega

theorem terminalCut {v : Row}
    (p : Rightmost v ((c n false).row 265) ((c n false).tap 7)) :
    ¬EmptyPair (c n false) v 2 ∧ ∀ j q,¬parse (c n false) v j ⟨q,[]⟩=true := by
  constructor
  · exact fun w => p.1 (w.1.trans (visit n).2.2.2.2.2.2.1.1.symm)
  intro j q u
  obtain ⟨e,f⟩ := veto n p u
  have r : j<3 := by
    apply Nat.lt_of_not_ge;intro l
    have d : 128∣age j ⟨q,[]⟩ := Nat.dvd_trans
      (Nat.pow_dvd_pow 2 (show 7≤3*j by omega)) (aligned ..)
    omega
  have z := (emptyMod (⟨q,[]⟩ : Memory)).mpr rfl
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;>
    unfold age size at e f <;> omega

def later (n : Nat) := frame (edited n 100 142) 136

theorem blocked :
    (¬EmptyPair (c n false) (edited n 236 278) 2 ∧
      ∀ j q,¬parse (c n false) (edited n 236 278) j ⟨q,[]⟩=true) ∧
    (¬EmptyPair (c n false) (later n) 2 ∧
      ∀ j q,¬parse (c n false) (later n) j ⟨q,[]⟩=true) := by
  refine ⟨terminalCut n (changed n (t:=236) (by rw [tap7];unfold site;omega)),
    terminalCut n ?_⟩
  have h := Ruler.front (changed n (t:=100) (r:=142) (by rw [tap7];unfold site;omega)) 136
  rw [show (265:Nat)=29+100+136 from rfl,Fast.Clock.add,show (c n false).P=1 by rfl,
    Nat.one_mul]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
